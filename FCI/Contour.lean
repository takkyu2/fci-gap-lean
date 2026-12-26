module

public import FCI.FiniteRange
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Smooth contour projections in the presence of level crossings
-/

@[expose] public section
noncomputable section
open Matrix Real Filter Topology MeasureTheory
open scoped ContDiff
namespace FCI.Berry
open Box

theorem smooth_interval {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) {f : Twist × ℝ → E} (hf : ContDiff ℝ ∞ f) (a b : ℝ) :
    ContDiff ℝ n (fun t : Twist => ∫ x in a..b, f (t,x)) := by
  induction n generalizing E with
  | zero =>
    have hd (t : Twist) := intervalIntegral.hasFDerivAt_integral_of_contDiffOn
      (μ := volume) (f := fun t x => f (t,x)) (x₀ := t) (a := a) (b := b)
      Filter.univ_mem (hf.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contDiffOn
    rw [Nat.cast_zero,contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  | succ n ih =>
    have hd (t : Twist) := intervalIntegral.hasFDerivAt_integral_of_contDiffOn
      (μ := volume) (f := fun t x => f (t,x)) (x₀ := t) (a := a) (b := b)
      Filter.univ_mem (hf.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contDiffOn
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun t => (hd t).differentiableAt,by simp,?_⟩
    rw [funext fun t => (hd t).fderiv]
    have he (t : Twist) (x : ℝ) : fderiv ℝ (fun u => f (u,x)) t =
        (fderiv ℝ f (t,x)).comp (ContinuousLinearMap.inl ℝ Twist ℝ) :=
      (((hf.differentiable (by simp) (t,x)).hasFDerivAt).comp t
        ((hasFDerivAt_id (𝕜 := ℝ) t).prodMk (hasFDerivAt_const x t))).fderiv
    simp_rw [he]
    exact ih ((hf.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const)

variable {U : Type*} [Fintype U] [DecidableEq U]

def pencil (A : Matrix U U ℂ) (z : ℂ) := z • (1 : Matrix U U ℂ) - A
def contour (R : ℝ) (A : Matrix U U ℂ) : Matrix U U ℂ :=
  .of fun i j => (2*(π:ℂ)*Complex.I)⁻¹ * ∮ z in C(0,R), (pencil A z)⁻¹ i j

def Separated (R : ℝ) (A : Matrix U U ℂ) :=
  ∀ z : ℂ, ‖z‖ = R → IsUnit (pencil A z).det

theorem smooth_inverse {A : Twist × ℝ → Matrix U U ℂ}
    (ha : ∀ i j, ContDiff ℝ ∞ (fun x => A x i j)) (hn : ∀ x, IsUnit (A x).det) (i j : U) :
    ContDiff ℝ ∞ (fun x => (A x)⁻¹ i j) := by
  have hd {B : Twist × ℝ → Matrix U U ℂ} (hb : ∀ i j, ContDiff ℝ ∞ (fun x => B x i j)) :
      ContDiff ℝ ∞ (fun x => (B x).det) := by
    simp only [Matrix.det_apply']
    exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => hb (σ i) i)
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,
    Matrix.adjugate_apply]
  apply ((hd ha).inv fun t => (hn t).ne_zero).mul
  apply hd
  intro k l
  by_cases he : k = j
  · subst k
    simpa using (contDiff_const (𝕜 := ℝ) (E := Twist × ℝ) (n := ∞)
      (c := (Pi.single i 1 : U → ℂ) l))
  · simpa [Matrix.updateRow_ne he] using ha k l

theorem smooth_contour {A : Twist → Matrix U U ℂ} {R : ℝ} (hr : 0 ≤ R)
    (ha : Smooth A) (hn : ∀ t, Separated R (A t)) :
    Smooth (fun t => contour R (A t)) := by
  intro i j
  let B := fun x : Twist × ℝ => pencil (A x.1) (circleMap 0 R x.2)
  have hc : ContDiff ℝ ∞ (fun x : Twist × ℝ => circleMap 0 R x.2) :=
    (contDiff_circleMap _ _).comp contDiff_snd
  have hb (k l : U) : ContDiff ℝ ∞ (fun x => B x k l) :=
    (hc.mul contDiff_const).sub ((ha k l).comp contDiff_fst)
  have he (x : Twist × ℝ) : IsUnit (B x).det :=
    hn x.1 _ (by rw [norm_circleMap_zero,abs_of_nonneg hr])
  simp only [contour,of_apply,circleIntegral,deriv_circleMap,smul_eq_mul]
  apply ContDiff.mul contDiff_const
  exact contDiff_infty.mpr fun n =>
    smooth_interval n ((hc.mul contDiff_const).mul (smooth_inverse hb he i j)) _ _

end FCI.Berry
