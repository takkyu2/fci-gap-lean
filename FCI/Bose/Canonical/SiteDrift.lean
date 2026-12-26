module

public import FCI.Bose.Canonical.Ceiling

/-!
# The contact drift from the removal of one physical boson
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Twist} {x y z u : ℂ}
variable {v : Full L H K}
open JetSeries Radial
variable {w : Full L H K} {p : ℂ → ℝ} {s a b : ℝ} {N : ℕ}
open Matrix
variable {hp : Mild p}

def unitRow (i : SiteId L H) := (1 : Matrix (SiteId L H) (SiteId L H) ℂ) i

def component (t : Twist) (v : Full L H K) (i : SiteId L H) (y : ℂ) :=
  drift (probe L H t y) (unitRow i) v

theorem site_drift (t : Twist) (hv : Below n v) (hk : n < K) (i : SiteId L H) (y : ℂ) :
    component t v i y = 2 * ip ((coeff:ℂ) •
      (probe L H t y i • row L H K t y (down K i v))) (removed t v y) := by
  have hz : kernel (probe L H t y) (unitRow i) = probe L H t y i := by
    simp [kernel,unitRow,Matrix.one_apply]
  rw [component,drift_eq _ _ hv hk,hz,unitRow,id_row]
  rfl

theorem sum_component (t : Twist) (hv : Below n v) (hk : n < K) (y : ℂ) :
    ∑ i, component t v i y = 2 * mass t v y := by
  simp only [site_drift t hv hk,← mul_sum,← ip_sum,← smul_sum]
  have he : ∑ i, probe L H t y i • row L H K t y (down K i v) =
      row L H K t y (row L H K t y v) := by
    conv_rhs => arg 2; rw [row,mode_apply]
    rw [map_sum]
    exact sum_congr rfl fun _ _ => (map_smul ..).symm
  rw [he,mass,← ip_self]
  rfl

theorem coeff_abs : |coeff| ≤ 1 := by
  exact le_of_sq_le_sq (by rw [sq_abs,coeff_sq]; norm_num) zero_le_one

theorem Ceiling.component_bound {D : ℝ} (hd : Ceiling θ v D) (hs : Sampled L H θ)
    (hv : Below n v) (hk : n < K) (hq : Vacant θ v) (i : SiteId L H) (y : ℂ) :
    |component θ v i y| ≤ 6 * √(‖v‖^2+D) * ‖removed θ v y‖ * ‖probe L H θ y i‖ := by
  have ht : ‖row L H K θ y (down K i v)‖ ≤ 3 * √(‖v‖^2+D) := by
    have hp := hd.nn
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (by positivity)]
    linarith only [hp,hd.two hs hv hk hq y i,sq_nonneg ‖v‖]
  rw [site_drift θ hv hk,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  refine (mul_le_mul_of_nonneg_left
    ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [norm_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul coeff_abs
    (mul_le_mul_of_nonneg_left ht (norm_nonneg _)) (by positivity) zero_le_one)
    (norm_nonneg _)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  ring

theorem Least.site [NeZero L] [NeZero H] (h : Least θ hp n s a v) (hk : n+2 < K)
    (hs : s < 1) (i : SiteId L H) : drain θ p v (unitRow i) ≤ s * ‖down K i v‖^2 := by
  have hl := h.test hk (unitRow i)
  have he : unitRow i ᵥ* upper L H θ = upper L H θ i :=
    congrFun (one_mul (upper L H θ)) i
  rw [he,h.vacant hk hs i,unitRow,id_row,ip,inner_zero_right,Complex.zero_re,add_zero] at hl
  exact hl

end FCI.Bose.Canonical
