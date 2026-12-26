module

public import FCI.Guarded

/-!
# Distant readings keep their own precision throughout the multiscale path
-/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open Fock _root_.FCI.Frame Jets Harmonic

variable {L H : ℕ}

namespace Motion

open Matrix
variable [NeZero L] [NeZero H] (θ : Twist) (u v z : ℂ)

open Flow Cooling Screen MetricPath Routing

set_option exponentiation.threshold 4096

variable {ι : Type} {s : Finset ι} {b B : ℕ} {x y : ι → Point} {c : Cell L H}

variable {θ} {r l ε δ : ℝ} {m W : ℕ} {p : List ℕ}

def Remote (B : ℕ) (s : Finset ι) (y : ι → Point) (q : Point) :=
  InBox (side B) q ∧ ∀ i ∈ s, ∀ a ≤ y i, ¬Routing.Near (2*B^2) a q

theorem Guarded.walk (h : Guarded L H θ B m r) (hw : Walk s p x y)
    (hs : ∀ b ∈ p, m ≤ b ∧ b ≤ B ∧ 512*l ≤ b ∧ Routing.fee B ≤ Routing.fee b*δ)
    (hy : ∀ i ∈ s, InBox (side B) (y i)) (c : Cell L H) :
    ∃ U : EndC L H, Carries θ c s x y r l (spend p) U ∧
      ∀ q, Remote B s y q → Still θ (place c q) r l (spend p*δ) U := by
  induction hw with
  | nil he =>
    refine ⟨_,Carries.refl he,?_⟩
    intro q _ n w _ _ A _
    simp [spend]
  | @cons x y z b p step rest ih =>
    obtain ⟨hm,hb,hl,hf⟩ := hs b (by simp)
    obtain ⟨U,hu,ha⟩ := h hm hb hl (fun i hi => (hy i hi).mono (rest.mono i hi)) step c
    obtain ⟨V,hv,hb'⟩ := ih (fun k hk => hs k (by simp [hk])) hy
    rw [show spend (b::p) = Routing.fee b + spend p by simp [spend]]
    refine ⟨_,hu.trans hv,?_⟩
    intro q hq n w hw hn A ht
    have h₁ := ha q hq.1 (fun i hi => hq.2 i hi _ (rest.mono i hi)) hw hn A ht
    have h₂ := hb' q hq (hu.2.1 hw) ((unit_vec hu.1 _).trans hn) A ht
    rw [mul_apply_eq_comp,add_mul]
    exact (abs_sub_le ..).trans (add_le_add (h₁.trans hf) h₂)

theorem fee_scale (hb : 0 < b) (hw : b ≤ W) :
    Routing.fee (W^2) ≤ Routing.fee b*(1/(W:ℝ)^4) := by
  have hh : 0 < W := hb.trans_le hw
  have hx : (1:ℝ) ≤ W := by exact_mod_cast hh
  unfold Routing.fee
  push_cast
  rw [← pow_mul,div_mul_div_comm,one_mul]
  apply one_div_le_one_div_of_le (by positivity)
  exact le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hw) 1028) (by positivity))
    (by rw [← pow_add]; exact pow_le_pow_right₀ hx (by decide))

end Motion
end FCI.Box
