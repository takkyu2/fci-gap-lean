module

public import FCI.RootSeries

/-!
# Locality of inverse conjugations for a nonautonomous evolution
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset Filter Topology Metric Real
namespace FCI.Radius
open Cooling
open Box Screen Fock Flow

variable {L H : ℕ} [NeZero L] [NeZero H] {r V M N R D : ℝ} {x y c : Cell L H}
  {A B K : EndC L H} {S T : Finset (Cell L H)}

open Filtering
section
omit [NeZero L] [NeZero H]
variable {d : Scale L H r V} {G : ℝ → EndC L H} {C s t : ℝ}

def push (G : ℝ → EndC L H) (A : EndC L H) (s : ℝ) :=
  ordered G s * A * star (ordered G s)

theorem push_deriv (h : Driven G C) (A : EndC L H) (s : ℝ) :
    HasDerivAt (push G A) (adjointAction (G s) (push G A s)) s := by
  simpa only [Pi.mul_def,push,action,star_mul,h.skew,mul_neg,sub_eq_add_neg,mul_assoc]
    using! ((h.deriv s).mul_const A).mul (h.deriv s).star

theorem back_path (h : Driven G C) (A : EndC L H) (t s : ℝ) :
    HasDerivAt (fun r => push G A (t-r))
      (adjointAction (-(G (t-s))) (push G A (t-s))) s := by
  have he := (push_deriv h A (t-s)).scomp s ((hasDerivAt_id' s).const_sub t)
  have hi (X Y : EndC L H) : adjointAction (-X) Y = -adjointAction X Y := by
    rw [action,action,neg_mul,mul_neg,neg_sub_neg,neg_sub]
  rw [hi]
  simpa only [Function.comp_def,neg_smul,one_smul] using! he

theorem pull_error (h : Driven G C) (hm : 0 ≤ M) (ht : 0 ≤ t)
    (hg : ∀ s ∈ Set.Icc 0 t, Distributed d M (G s)) (ha : Series d x N A) (R : ℝ) :
    error (Supported.space (sites (d.region x R)) 0) (Flow.pull (ordered G t) A) ≤
      N*V*exp ((speed V M+1)*t-(r/2)*R) := by
  let B := Flow.pull (ordered G t) A
  have hh : DrivenOn d M t (fun s => -(G (t-s))) (fun s => push G B (t-s)) := by
    refine ⟨ht,hm,back_path h B t,fun s _ => ?_,fun s hs => ?_⟩
    · rw [star_neg (G _),h.skew]
    exact (hg (t-s) ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩).neg
  have he : push G B (t-0) = A := by
    rw [sub_zero,push]
    simpa only [B,Flow.pull_apply,star_star] using pull_conjugate (h.unit t) A
  have hi := hh.region (c := x) (N := N) (by rw [he]; exact ha) R
  simpa only [sub_self,push,h.init,star_one,one_mul,mul_one] using! hi

def movingGain (r M V : ℝ) := packing r*(1+V)*exp (speed V M+1)

theorem movingGain_one {ν : ℝ} (hv : 0 < ν) (hm : 0 ≤ M) (hV : 0 ≤ V) :
    packing ν ≤ movingGain ν M V := by
  have hh := packing_pos hv
  refine (le_mul_of_one_le_right hh.le (le_add_of_nonneg_right hV)).trans ?_
  exact le_mul_of_one_le_right (by positivity) (one_le_exp_iff.mpr (velocity_pos V hm).le)

end

variable {G : ℝ → EndC L H} {C t : ℝ}

theorem pull_local {ν : ℝ} (hv : 0 < ν) (h : Driven G C) (hm : 0 ≤ M)
    (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hg : ∀ s ∈ Set.Icc 0 t, Distributed
      (Scale.rooted L H (show 0 < ν/8 by positivity)) M (G s))
    (ha : SqrtTail x 0 ν 1 N A) :
    SqrtTail x 0 (ν/8/2) 1 (N*movingGain ν M (rootVolume (ν/8/2) 0))
      (Flow.pull (ordered G t) A) := by
  let V := rootVolume (ν/8/2) 0
  have hs := root_series hv ha
  have hn := ha.nn
  have hp := packing_pos hv
  have hV : 0 ≤ V := rootVolume_nn ..
  refine approx_sqrt (by positivity) ((pull_norm (h.unit t) A).trans
    (hs.norm.trans (mul_le_mul_of_nonneg_left (movingGain_one hv hm hV) hn))) ?_
  intro z hz
  have he := pull_error h hm ht.1 hg hs z
  rw [root_region _ (zero_le_one.trans hz)] at he
  refine he.trans ?_
  have hb : exp ((speed V M+1)*t-(ν/8/2)*z) ≤ exp (speed V M+1)*exp (-(ν/8/2)*z) := by
    rw [← exp_add,neg_mul,← sub_eq_add_neg,exp_le_exp]
    exact sub_le_sub (mul_le_of_le_one_right (velocity_pos V hm).le ht.2) le_rfl
  change N*packing ν*V*_ ≤ N*movingGain ν M V*_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
    (by positivity : 0 ≤ N*packing ν)) hb (exp_pos _).le (by positivity)).trans_eq ?_
  unfold movingGain
  ring

end FCI.Radius
