module

public import FCI.OneBody

/-!
# The unprojected two-orbital Hamiltonian and interband comparison

The one interaction at each cell has coefficient one. A projection occurs
only in an auxiliary estimate, never in the definition of the interaction.
-/

@[expose] public section
noncomputable section
open Finset Matrix
open scoped InnerProductSpace ComplexOrder
namespace FCI.Fock

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem repulsion_energy (ψ : State (Orb X)) :
    energy (repulsion X) ψ = ∑ x, ‖ann (x,1) (ann (x,0) ψ)‖^2 := by
  simp only [repulsion, energy, LinearMap.sum_apply, inner_sum, LinearMap.comp_apply,
    Complex.re_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [occ_pair (by simp), Complex.ofReal_re]

theorem repulsion_pos (ψ : State (Orb X)) : 0 ≤ energy (repulsion X) ψ := by
  rw [repulsion_energy]
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem repulsion_adj : LinearMap.adjoint (repulsion X) = repulsion X := by
  unfold repulsion
  rw [map_sum]
  apply sum_congr rfl
  intro x _
  have o (i : Orb X) : LinearMap.adjoint (occ i) = occ i := by
    simp [occ, LinearMap.adjoint_comp]
  rw [LinearMap.adjoint_comp, o, o]
  apply LinearMap.ext
  intro ψ
  apply PiLp.ext
  intro s
  simp only [LinearMap.comp_apply, occ_at]
  split_ifs <;> rfl

theorem physical_adj {h : Hopping X} (hh : h.IsHermitian) (μ : ℝ) (N₀ : ℕ) :
    LinearMap.adjoint (physical h μ N₀) = physical h μ N₀ := by
  simp only [physical, bare, charge, map_sub, map_add, dΓ_adj, repulsion_adj, hh.eq,
    map_smulₛₗ, Complex.conj_ofReal, conjTranspose_one, map_natCast, LinearMap.adjoint_id]

theorem bare_energy (h : Hopping X) (ψ : State (Orb X)) :
    energy (bare h) ψ = energy (dΓ h) ψ + energy (repulsion X) ψ := by
  simp [bare, energy, inner_add_right]

theorem scale_pos : 0 < pairScale :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 21/100) contact_weight

theorem lower_pair {P : Hopping X} (hp : Projector P) (ψ : State (Orb X)) (x : X) :
    sample P ψ x ≤ 7 * ‖ann (x,1) (ann (x,0) ψ)‖^2 +
    30 * (‖mode ((1-P) (x,0)) ψ‖^2 + ‖mode ((1-P) (x,1)) ψ‖^2) := by
  exact bare_contact _ _ _ _ _ _ ψ (split P (x,0)) (split P (x,1))
    (mode_mode _ _) (ann_contract _) (contract _ (hp.row _))
    (div_nonneg (sq_nonneg _) scale_pos.le) (mul_div_cancel₀ _ scale_pos.ne').symm

/-- Uniform in the finite lattice, all phases and particle numbers. -/
theorem interband {P : Hopping X} (hp : Projector P) (ψ : State (Orb X)) :
    samples P ψ ≤ 7 * energy (repulsion X) ψ + 30 * energy (dΓ (1-P)) ψ := by
  rw [samples, repulsion_energy, hp.compl.count, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun x _ => lower_pair hp ψ x

theorem empty_upper {P : Hopping X} (hp : Projector P) {ψ : State (Orb X)}
    (h : energy (dΓ (1-P)) ψ = 0) :
    samples P ψ = energy (repulsion X) ψ / pairScale := by
  rw [samples, repulsion_energy, sum_div]
  refine sum_congr rfl fun x _ => ?_
  have h0 := upper_zero hp h (x,0)
  have h1 := upper_zero hp h (x,1)
  rw [sample, split P (x,0), LinearMap.add_apply, h0, add_zero,
    split P (x,1), LinearMap.add_apply, mode_mode ((1-P) (x,1)), h1, map_zero, neg_zero, add_zero]

theorem physical_cap {P : Hopping X} (hp : Projector P) {ψ : State (Orb X)}
    (h : energy (dΓ (1-P)) ψ = 0) (x : X)
    (hrow : weight (P (x,1)) ≤ p₁/frameFloor * (1+1/100)) :
    ‖ann (x,1) ψ‖^2 ≤ 29/100 * ‖ψ‖^2 := by
  rw [split P (x,1), LinearMap.add_apply, upper_zero hp h, add_zero]
  exact (bound _ _).trans
    (mul_le_mul_of_nonneg_right (hrow.trans derivative_weight) (sq_nonneg _))

/-- Five units of the upper-band particle number remain for charge estimates.
The factor seven in front of the physical parent works on the whole space. -/
theorem bare_lb {P h : Hopping X} (hp : Projector P)
    (hh : (h - (5:ℂ) • (1-P)).PosSemidef) (ψ : State (Orb X)) :
    samples P ψ + 5 * energy (dΓ (1-P)) ψ ≤ 7 * energy (bare h) ψ := by
  have h5 := lift_lb (r := 5) (A := h) (B := 1-P) (by norm_num; exact hh) ψ
  rw [bare_energy]
  linarith [interband hp ψ]

end FCI.Fock
