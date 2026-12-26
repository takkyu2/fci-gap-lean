module

public import FCI.Bose.Bridge.Reset
public import FCI.HopSum

/-!
# A norm-one channel whose output states have binary occupation at one site
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Bridge
open Fock Cooling Canonical Loss
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : ℕ}
    {S T : Finset ι} {d e : ℤ} {A B : Op ι} {i j : ι}
open Relax Cap
variable {X Y : Bounded ι}

def rinse (i : ι) : Channel (Room ι) := ∑ a, Cooling.pull (toObs (reset i a))

theorem rinse_inner (i : ι) (X : Bounded ι) (v w : Room ι) :
    ⟪v,rinse i X w⟫_ℂ = ∑ a, ⟪reset i a v,X (reset i a w)⟫_ℂ := by
  simp only [rinse,sum_apply,_root_.inner_sum,Cooling.pull_inner]
  rfl

theorem rinse_apply (i : ι) (X : Bounded ι) (v : Room ι) :
    rinse i X v = ∑ a, LinearMap.adjoint (reset i a) (X (reset i a v)) := by
  apply ext_inner_left ℂ
  intro w
  simp only [rinse_inner,_root_.inner_sum,LinearMap.adjoint_inner_right]

theorem rinse_one (i : ι) : rinse i 1 = 1 := by
  apply ContinuousLinearMap.ext
  intro v
  have he := LinearMap.congr_fun (reset_complete i) v
  rw [rinse_apply]
  simpa only [LinearMap.sum_apply,LinearMap.comp_apply,one_apply_eq_self] using! he

theorem reset_total (i : ι) (v : Room ι) :
    ∑ a, ‖reset i a v‖^2 = ‖v‖^2 := by
  have he := congrArg Complex.re (rinse_inner i 1 v v)
  rw [rinse_one,Complex.re_sum] at he
  change Hol.ip v v = ∑ a, Hol.ip (reset i a v) (reset i a v) at he
  simpa only [Hol.ip_self] using he.symm

theorem rinse_le (i : ι) (X : Bounded ι) : ‖rinse i X‖ ≤ ‖X‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  apply Box.Mesh.self_test (by positivity)
  suffices HE : ∀ w, ‖⟪w,rinse i X v⟫_ℂ‖ ≤ ‖w‖ * (‖X‖ * ‖v‖) from HE _
  intro w
  rw [rinse_inner,mul_left_comm]
  have hh : (∑ a, ‖reset i a w‖ * ‖reset i a v‖) ≤ ‖w‖ * ‖v‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,← reset_total i w,← reset_total i v]
    exact sum_mul_sq_le_sq_mul_sq ..
  refine (norm_sum_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hh (norm_nonneg _)))
  rw [mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [mul_left_comm]
  exact (norm_inner_le_norm ..).trans
    (mul_le_mul_of_nonneg_left (X.le_opNorm _) (norm_nonneg _))

end FCI.Bose.Bridge
