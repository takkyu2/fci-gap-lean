module

public import FCI.Bose.Canonical.Entire
public import FCI.Bose.Canonical.Schur

/-!
# Reproduction of the diagonal two-body contraction on the plane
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

variable (t : Twist) (v : Full L H K)

def direct (t : Twist) (v : Full L H K) (x y : ℂ) :=
  carrier (small x) (small y)^2 * ⟪removed t v x,removed t v y⟫_ℂ

theorem direct_cont : Continuous (Function.uncurry (direct t v)) :=
  ((carrier_cont.comp ((small_cont.comp continuous_fst).prodMk
    (small_cont.comp continuous_snd))).pow 2).mul (((removed_cont t v).comp continuous_fst).inner
      ((removed_cont t v).comp continuous_snd))

theorem direct_norm (x y : ℂ) : ‖direct t v x y‖ ≤
    bell (1/2) (y-x) * (‖removed t v x‖ * ‖removed t v y‖) := by
  rw [direct,norm_mul,norm_pow,carrier_norm,← exp_nat_mul,bell,← small_sub,norm_small]
  push_cast
  rw [show 2*(-(‖y-x‖^2/2)/2) = -(1/2)*‖y-x‖^2 by ring]
  exact mul_le_mul_of_nonneg_left (norm_inner_le_norm ..) (exp_pos _).le

def analytic (t : Twist) (v : Full L H K) (x u : ℂ) :=
  (envelopeAt (small x):ℂ)^2 * Complex.exp (-2*conj (small x)*small u) *
    ⟪removed t v x,bx L H K t (small x+small u) v⟫_ℂ

theorem analytic_diff (x : ℂ) : Differentiable ℂ (analytic t v x) := by
  have hh : Differentiable ℂ (fun u => bx L H K t (small x+small u) v) :=
    (bx_diff t v).comp (by unfold small; fun_prop :
      Differentiable ℂ (fun u => small x+small u))
  exact (show Differentiable ℂ (fun u => (envelopeAt (small x):ℂ)^2 *
    Complex.exp (-2*conj (small x)*small u)) by unfold small; fun_prop).mul
      ((innerSL ℂ (removed t v x)).differentiable.comp hh)

theorem analytic_zero (x : ℂ) : analytic t v x 0 = (mass t v x:ℂ) := by
  have he : ⟪removed t v x,removed t v x⟫_ℂ = (‖removed t v x‖:ℂ)^2 :=
    inner_self_eq_norm_sq_to_K ..
  rw [mass,Complex.ofReal_pow,← he,analytic,show small 0 = 0 by simp [small],add_zero,
    mul_zero,Complex.exp_zero,mul_one]
  conv_rhs => rhs; rw [removed_eq]
  rw [inner_smul_right]

theorem direct_translate (x u : ℂ) :
    direct t v x (x+u) = bell 1 u • analytic t v x u := by
  rw [direct]
  conv_lhs => rhs; rhs; rw [removed_eq]
  rw [small_add,inner_smul_right,← mul_assoc,carrier_translate,
    analytic,Complex.real_smul,show bell 2 (small u) = bell 1 u by
      rw [bell,bell,norm_small]; congr 1; ring]
  ring

variable [NeZero L] [NeZero H]
theorem direct_int (x : ℂ) : Integrable (direct t v x) := by
  obtain ⟨M,hM,hb⟩ := bound_removed t v
  refine (((bell_int (show (0:ℝ) < 1/2 by norm_num)).comp_sub_right x).mul_const (M*M)).mono'
    ((direct_cont t v).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable ?_
  filter_upwards with y
  exact (direct_norm t v x y).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (hb x) (hb y) (norm_nonneg _) hM) (bell_pos ..).le)

theorem reproduce (x : ℂ) :
    ∫ y, direct t v x y = (π:ℂ) * mass t v x := by
  have hi := (direct_int t v x).comp_add_left x
  rw [← integral_add_left_eq_self _ x]
  simp_rw [direct_translate] at hi ⊢
  rw [Radial.mean (by norm_num) (analytic_diff t v x) hi,analytic_zero,Complex.real_smul,div_one]

end FCI.Bose.Canonical
