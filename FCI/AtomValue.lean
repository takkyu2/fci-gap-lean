module

public import FCI.HitRule
public import FCI.PostCharge

/-!
# The rate, first moment and retained part of the atomic rule
-/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory
open scoped InnerProductSpace
namespace FCI.Box
open _root_.FCI.Frame Fock Cooling

variable {L H : ℕ} {t : Twist} {x : Cell L H} {i : Kind}

theorem Atoms.bound (p : Atoms t x i) : ∑ j, p.price j ≤ 2 := by
  have h := sum_le_sum (s := univ) fun j _ =>
    mul_le_mul_of_nonneg_left (intensity_le i (p.z j)) (p.pos j)
  rw [← sum_mul,p.mass] at h
  exact h.trans_eq (by field_simp)

theorem Atoms.rate (p : Atoms t x i) (v w : Space L H) :
    (∑ j, (p.price j:ℂ) * ⟪hit t x i (p.z j) v,hit t x i (p.z j) w⟫_ℂ) =
      ⟪v,piece t x i w⟫_ℂ := by
  rw [piece_inner]
  exact p.inner 1 v w

theorem Atoms.rate_re (p : Atoms t x i) (v w : Space L H) :
    (∑ j, p.price j * (⟪hit t x i (p.z j) v,hit t x i (p.z j) w⟫_ℂ).re) =
      (⟪v,piece t x i w⟫_ℂ).re := by
  rw [← p.rate,Complex.re_sum]
  simp only [Complex.re_ofReal_mul]

theorem Atoms.energy (p : Atoms t x i) (v : Space L H) :
    (∑ j, p.price j * ‖hit t x i (p.z j) v‖^2) = Fock.energy (piece t x i) v := by
  have h (v : Space L H) : (⟪v,v⟫_ℂ).re = ‖v‖^2 :=
    (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) v).symm
  simpa only [h,Fock.energy] using p.rate_re v v

theorem Atoms.expectation (p : Atoms t x i) (A : Op (Orb (Cell L H))) (v : Space L H) :
    (∑ j, p.price j * Fock.energy A (hit t x i (p.z j) v)) =
      ∫ z in tile 1 1 0, intensity i z * Fock.energy A (hit t x i z v) := by
  let B := LinearMap.toContinuousLinearMap A
  have hi : IntegrableOn (fun z => (intensity i z:ℂ) *
      ⟪hit t x i z v,B (hit t x i z v)⟫_ℂ) (tile 1 1 0) :=
    ((Complex.continuous_ofReal.comp (intensity_cont i)).mul
      ((hit_cont t x i v).inner (B.continuous.comp (hit_cont t x i v)))).continuousOn.integrableOn_compact
        (compact_tile ..)
  have h := congrArg Complex.re (p.inner B v v)
  simp only [Complex.re_sum,Complex.re_ofReal_mul] at h
  refine h.trans ((integral_re hi).symm.trans ?_)
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ => Complex.re_ofReal_mul ..)

variable [NeZero L] [NeZero H]

def farOp (t : Twist) (x : Cell L H) (R : ℝ) : Op (Orb (Cell L H)) :=
  ∑ y, if sep x y ≤ R then 0 else localOp t y

theorem far_energy (t : Twist) (x : Cell L H) (R : ℝ) (v : Space L H) :
    Fock.energy (farOp t x R) v = far t x R v := by
  rw [farOp,energy,LinearMap.sum_apply,inner_sum,Complex.re_sum,far]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : sep x y ≤ R
  · simp [h]
  · rw [ite_eq_right h,ite_eq_right h]
    exact cell_energy t y v

theorem Atoms.distant (p : Atoms t x i) (R : ℝ) (v : Space L H) :
    (∑ j, p.price j * far t x R (hit t x i (p.z j) v)) = Box.distant t x R i v := by
  simpa only [far_energy,Box.distant] using p.expectation (farOp t x R) v

end FCI.Box
