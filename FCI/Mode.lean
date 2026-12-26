module

public import FCI.Fock
public import FCI.Pauli

/-!
# Rows of one-particle maps as fermionic modes

The convention is linear in the row of coefficients. In particular a row
of an orthogonal projection is used with its original phases.
-/

@[expose] public section
noncomputable section
open Finset
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Fock

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

@[simp] theorem ann_adj (i : ι) : LinearMap.adjoint (ann i) = create i := by
  apply LinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  rw [LinearMap.adjoint_inner_right, ann_inner]

@[simp] theorem create_adj (i : ι) : LinearMap.adjoint (create i) = ann i := by
  rw [← ann_adj, LinearMap.adjoint_adjoint]

theorem occ_ann {i j : ι} (hij : i ≠ j) (ψ : State ι) :
    occ i (ann j ψ) = ann j (occ i ψ) := by
  apply PiLp.ext
  intro s
  by_cases h : i ∈ s <;> simp [ann_at, occ_at, h, hij]

theorem occ_pair {i j : ι} (hij : i ≠ j) (ψ : State ι) :
    ⟪ψ, occ i (occ j ψ)⟫_ℂ = (‖ann j (ann i ψ)‖^2 : ℝ) := by
  change ⟪ψ, create i (ann i (occ j ψ))⟫_ℂ = _
  rw [← ann_inner, ← occ_ann hij.symm]
  change ⟪ann i ψ, create j (ann j (ann i ψ))⟫_ℂ = _
  rw [← ann_inner, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
  rfl

theorem mode_apply (v : ι → ℂ) (ψ : State ι) :
    mode v ψ = ∑ i, v i • ann i ψ := by
  simp [mode, LinearMap.sum_apply]

theorem mode_add (v w : ι → ℂ) :
    mode (fun i => v i + w i) = mode v + mode w := by
  simp [mode, add_smul, sum_add_distrib]

theorem mode_mode (v w : ι → ℂ) (ψ : State ι) :
    mode v (mode w ψ) = -mode w (mode v ψ) := by
  simp only [mode_apply, map_sum, map_smul, smul_sum]
  rw [sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [ann_ann, smul_neg, smul_neg, smul_comm]

theorem mode_self (v : ι → ℂ) (ψ : State ι) : mode v (mode v ψ) = 0 := by
  have h := mode_mode v v ψ
  have h' : (2:ℂ) • mode v (mode v ψ) = 0 := by
    rw [two_smul, ← neg_eq_iff_add_eq_zero]
    exact h.symm
  exact (smul_eq_zero.mp h').resolve_left (by norm_num)

theorem ann_mode_adj (i : ι) (w : ι → ℂ) (ψ : State ι) :
    ann i (LinearMap.adjoint (mode w) ψ) + LinearMap.adjoint (mode w) (ann i ψ) =
      conj (w i) • ψ := by
  simp only [mode, map_sum, map_smulₛₗ, ann_adj, LinearMap.sum_apply,
    LinearMap.smul_apply, RingHom.id_apply, ← sum_add_distrib, ← smul_add, ann_create]
  rw [sum_eq_single i]
  · simp
  · intro j _ h
    simp [Ne.symm h]
  · simp

theorem car (v w : ι → ℂ) (ψ : State ι) :
    mode v (LinearMap.adjoint (mode w) ψ) + LinearMap.adjoint (mode w) (mode v ψ) =
      (∑ i, v i * conj (w i)) • ψ := by
  rw [mode_apply, mode_apply v, map_sum, sum_smul, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul, ← smul_add, ann_mode_adj, mul_smul]

omit [DecidableEq ι] in
def weight (v : ι → ℂ) : ℝ := ∑ i, ‖v i‖ ^ 2

theorem bound (v : ι → ℂ) (ψ : State ι) : ‖mode v ψ‖^2 ≤ weight v * ‖ψ‖^2 := by
  apply FCI.mode_sq (LinearMap.toContinuousLinearMap (mode v)) (weight v) _ ψ
  intro x
  rw [← LinearMap.adjoint_toContinuousLinearMap]
  change mode v (LinearMap.adjoint (mode v) x) + LinearMap.adjoint (mode v) (mode v x) = _
  rw [car]
  simp [weight, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem contract (v : ι → ℂ) (h : weight v ≤ 1) (ψ : State ι) :
    ‖mode v ψ‖ ≤ ‖ψ‖ := by
  have t := (bound v ψ).trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))
  nlinarith [norm_nonneg ψ, norm_nonneg (mode v ψ)]

theorem ann_contract (i : ι) (ψ : State ι) : ‖ann i ψ‖ ≤ ‖ψ‖ := by
  have h := FCI.mode_sq (LinearMap.toContinuousLinearMap (ann i)) 1 (by
    intro x
    rw [← LinearMap.adjoint_toContinuousLinearMap, ann_adj]
    change ann i (create i x) + create i (ann i x) = _
    simp [ann_create]) ψ
  change ‖ann i ψ‖^2 ≤ 1 * ‖ψ‖^2 at h
  nlinarith [norm_nonneg ψ, norm_nonneg (ann i ψ)]

end FCI.Fock
