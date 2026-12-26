module

public import FCI.Bose.Canonical.Joint
public import FCI.Bose.Canonical.Extract

/-!
# Extraction of each bidegree in the relative coordinates
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Twist} {x y z : ℂ}
variable {v : Full L H K}
open JetSeries Radial

variable (t : Twist) (v : Full L H K)
open Cert (Index₂ orders u rot jointFact splitFact)
open EvenCert (dim)

theorem facing_poly_diff (d : ℕ) :
    Differentiable ℂ (fun b => tay (fFour t v 1 b) d) := by
  simp only [fFour,fourVec_tay]
  fun_prop

theorem facing_poly (d : ℕ) :
    (fun b => tay (fFour t v 1 b) d) =
      fun b => ∑ r ∈ range (d+1), b^r • relColumn t v d r := by
  have hd : Differentiable ℂ (fun b : ℂ => ∑ r ∈ range (d+1), b^r • relColumn t v d r) := by
    fun_prop
  refine (Complex.analyticOnNhd_univ_iff_differentiable.mpr
    (facing_poly_diff t v d)).eq_of_frequently_eq
      (Complex.analyticOnNhd_univ_iff_differentiable.mpr hd)
      ((punctured Complex.continuous_ofReal Complex.ofReal_injective 0).frequently
        (Frequently.of_forall fun b => ?_))
  simpa only [Complex.ofReal_one,one_pow,mul_one,Complex.ofReal_pow] using fFour_tay t v 1 b d

def slice (r : ℕ) (a : ℂ) := tay (shape t v a) r

theorem along_first (b : ℂ) : Differentiable ℂ (fun a => shape t v a b) :=
  shape_diff t v differentiable_id (differentiable_const b)

theorem along_second (a : ℂ) : Differentiable ℂ (shape t v a) :=
  shape_diff t v (differentiable_const a) differentiable_id

theorem slice_diff (r : ℕ) : Differentiable ℂ (slice t v r) :=
  coeff_diff (shape_cont t v) (along_first t v) (along_second t v) r

theorem slice_eq (r : ℕ) (z : ℂ) :
    tay (fun b => fFour t v 1 b z) r = z^r • slice t v r z := by
  simp only [← shape_ray,mul_comm _ z,mul_one]
  exact tay_scale (along_second t v z) z r

theorem mixed_column (j r : ℕ) :
    relColumn t v (j+r) r = tay (slice t v r) j := by
  have hv : Differentiable ℂ (fun z => tay (fun b => fFour t v 1 b z) r) := by
    simp only [slice_eq]
    exact (differentiable_id.pow r).smul (slice_diff t v r)
  have he := Hol.swap (fFour_joint t v) (fFour_b_diff t v) (fFour_diff t v 1) r (j+r)
    (facing_poly_diff t v (j+r)) hv
  rw [facing_poly,funext (slice_eq t v r),tay_shift_degree (slice_diff t v r),
    tay_sum_fin (f := fun k b => b^k • relColumn t v (j+r) k)
      (fun i _ => by fun_prop)] at he
  simpa only [tay_vec_pow,sum_ite_eq,mem_range,ite_eq_left (by omega : r < j+r+1)] using he

end FCI.Bose.Canonical
