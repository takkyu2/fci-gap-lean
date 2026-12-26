module

public import FCI.Amplifier

/-!
# Fixed cost in root radius per amplification, at the original decay rate
-/

@[expose] public section
noncomputable section
open Finset Real
namespace FCI.Box
open Fock Cooling Signal

variable {L H : ℕ} [NeZero L] [NeZero H] {V W : Submodule ℂ (Space L H)}
  {ν l R δ : ℝ} {s : Finset (Cell L H)} {X : Cell L H → EndC L H} {v : Space L H}

def boostStep (ν : ℝ) := log 12 / ν

theorem boostStep_pos (hν : 0 < ν) : 0 < boostStep ν :=
  div_pos (log_pos (by norm_num)) hν

variable {x : Cell L H} {A : EndC L H}

theorem Detector.fifth (h : Detector V W x ν l 1 A) :
    Detector V W x ν l 81 (Signal.fifth A) := by
  have hs := h.square.square
  refine ⟨h.toPreserves.mul hs.toPreserves,?_,?_⟩
  · simp only [Signal.fifth,star_mul,h.symm,mul_assoc]
  · simpa only [Signal.fifth,zero_add,show (3:ℝ)*1*(3*(3*1*1)*(3*1*1))=81 by norm_num]
      using h.tail.mul hs.tail

theorem Detector.boostStep (h : Detector V W x ν l 1 A) :
    Detector V W x ν (l+Box.boostStep ν) 1 (amp A) := by
  have he : Detector V W x ν l 12 (amp A) :=
    (((h.scale 9).sub h.fifth).scale (1/8)).mono le_rfl (by norm_num)
  have hk : 12*attenuation ν (Box.boostStep ν) = 1 := by
    rw [Box.boostStep,attenuation,neg_mul,mul_div_cancel₀ _ h.tail.pos.ne',exp_neg,
      exp_log (by norm_num : (0:ℝ) < 12)]
    norm_num
  have hh := he.tail.spend (boostStep_pos h.tail.pos).le (by rw [hk]; exact amp_norm h.symm h.tail.norm)
  rw [hk] at hh
  exact ⟨he.toPreserves,he.symm,hh⟩

theorem Detector.boost (h : Detector V W x ν l 1 A) (n : ℕ) :
    Detector V W x ν (l+n*Box.boostStep ν) 1 (Signal.boost n A) := by
  induction n with
  | zero => simpa only [Signal.boost,Function.iterate_zero_apply,Nat.cast_zero,zero_mul,add_zero] using h
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,Signal.boost,Function.iterate_succ_apply']
    exact ih.boostStep

theorem Detects.fourth (h : Detects V W ν l 1 s X) (hν : 0 < ν) (hl : 1 ≤ l)
    (hw : v ∈ W) (hn : ‖v‖ = 1) (q n : ℕ) :
    ∑ x ∈ s, Cooling.val (X x) v ≤
      (8/9)^n*(l+n*boostStep ν)^q*demand V W ν q +
      16^n * ∑ x ∈ s, ‖X x (X x v)‖^2 := by
  have hu : Detects V W ν (l+n*boostStep ν) 1 s (fun x => Signal.boost n (X x)) :=
    fun x hx => (h x hx).boost n
  have hs := boostStep_pos hν
  have he := hu.sum (le_add_of_le_of_nonneg hl (by positivity)) zero_lt_one hw hn q
  refine (sum_le_sum fun x hx => boost_value (h x hx).symm (h x hx).tail.norm n v).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  rw [one_mul] at he
  exact add_le_add (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left he (by positivity)) le_rfl

end FCI.Box
