module

public import FCI.Bose.Cap.Height
public import FCI.Bose.Cap.Sampling

/-!
# Removing the extensive one-body term from a mixed occupation estimate
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Cap
open Canonical Hol
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K n : ℕ}
    {i j : ι} {v w : Ket ι K} {f : ι → ℂ}

theorem mixed (hf : ∑ j, ‖f j‖^2 ≤ 1) (hv : Free (mode K f v)) (i : ι) :
    ‖down K i (mode K f v)‖^2 ≤ ‖down K i (down K i v)‖^2 / 32 +
      33*‖mode K f v‖^2 + 16*‖mode K f (mode K f v)‖^2 := by
  have hi : ‖f i‖ ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [one_pow]
    exact (single_le_sum (f:=fun j => ‖f j‖^2) (fun j _ => sq_nonneg _) (mem_univ i)).trans hf
  let u := mode K f v
  let b := LinearMap.adjoint (mode K f) u
  let c := f i • down K i (mark K i (diff excess) v)
  have hb : ‖b‖^2 ≤ ‖mode K f u‖^2+‖u‖^2 := by
    rw [show b = _ from rfl,mode_norm f hv]
    exact add_le_add le_rfl (mul_le_of_le_one_left (sq_nonneg _) hf)
  have hc : ‖c‖ ≤ ‖down K i (down K i v)‖ := by
    rw [show c = _ from rfl,norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hi).trans (diff_le i v)
  have he : ip (mark K i excess v) b = ip (mark K i excess u) u + ip c u := by
    rw [ip,ip,ip,show b = _ from rfl,LinearMap.adjoint_inner_right,mode_mark,inner_add_left,
      Complex.add_re]
  have h₁ := (ip_bound (mark K i excess v) b).trans
    (mul_le_mul_of_nonneg_right (excess_le i v) (norm_nonneg _))
  have h₂ : -ip c u ≤ ‖down K i (down K i v)‖ * ‖u‖ := by
    have h := ip_bound (-c) u
    rw [ip,inner_neg_left,Complex.neg_re,norm_neg] at h
    exact h.trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
  rw [he] at h₁
  change ‖down K i u‖^2 ≤ _ + 33*‖u‖^2 + 16*‖mode K f u‖^2
  linarith only [height i u,h₁,h₂,hb,
    sq_nonneg (‖down K i (down K i v)‖-32*‖b‖),sq_nonneg (‖down K i (down K i v)‖-32*‖u‖)]

end FCI.Bose.Cap
