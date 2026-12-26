module

public import FCI.Model
public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Ordered eigenvalues and two min-max bounds with multiplicity

Mathlib orders the eigenvalues in decreasing order, so the physical
zero-based level i has index (Fin.rev i).
-/

@[expose] public section
noncomputable section
open Finset Module
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Level
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {A : Module.End ℂ E} {n : ℕ}

theorem symm (h : LinearMap.adjoint A = A) : A.IsSymmetric :=
  fun v w => by rw [← LinearMap.adjoint_inner_right,h]

omit [FiniteDimensional ℂ E] in
theorem skip (W : Submodule ℂ E) (b : OrthonormalBasis (Fin n) ℂ E)
    {k : ℕ} (hk : k < finrank ℂ W) (idx : Fin k → Fin n) :
    ∃ v ∈ W, v ≠ 0 ∧ ∀ i, b.repr v (idx i) = 0 := by
  let P : W →ₗ[ℂ] (Fin k → ℂ) :=
    LinearMap.pi fun i => (EuclideanSpace.proj (idx i)).toLinearMap.comp
      (b.repr.toLinearEquiv.toLinearMap.comp W.subtype)
  by_contra h
  have hi : Function.Injective P := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    apply Subtype.ext
    by_contra he
    exact h ⟨v.val,v.property,he,fun i => congrFun hv i⟩
  have := LinearMap.finrank_le_finrank_of_injective hi
  rw [finrank_pi,Fintype.card_fin] at this
  exact hk.not_ge this

theorem expansion (ha : A.IsSymmetric) (hn : finrank ℂ E = n) (v : E) :
    form A v = ∑ i, ha.eigenvalues hn i * ‖(ha.eigenvectorBasis hn).repr v i‖^2 := by
  let b := ha.eigenvectorBasis hn
  rw [form,← b.repr.inner_map_map v (A v),PiLp.inner_apply,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [RCLike.inner_apply,show b.repr (A v) i =
    (ha.eigenvalues hn i:ℂ) * b.repr v i from ha.eigenvectorBasis_apply_self_apply hn v i,
    mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.re_ofReal_mul,Complex.ofReal_re]

theorem upper (ha : A.IsSymmetric) (hn : finrank ℂ E = n) (i : Fin n)
    {W : Submodule ℂ E} (hW : i.val < finrank ℂ W)
    {a : ℝ} (h : ∀ v ∈ W, form A v ≤ a*‖v‖^2) :
    ha.eigenvalues hn i.rev ≤ a := by
  let b := ha.eigenvectorBasis hn
  obtain ⟨v,hv,hne,hz⟩ := skip W b hW (fun j => (j.castLE i.isLt.le).rev)
  have hpos : 0 < ‖v‖^2 := pow_pos (norm_pos_iff.mpr hne) _
  apply le_of_mul_le_mul_right _ hpos
  apply le_trans _ (h v hv)
  rw [expansion ha hn,← b.repr.norm_map v, PiLp.norm_sq_eq_of_L2, mul_sum]
  refine sum_le_sum fun j _ => ?_
  by_cases hj : j.rev.val < i.val
  · have he : b.repr v j = 0 := by
      have he : b.repr v j.rev.rev = 0 := hz ⟨j.rev.val,hj⟩
      rwa [Fin.rev_rev] at he
    change _ * ‖b.repr v j‖^2 ≤ _ * ‖b.repr v j‖^2
    rw [he,norm_zero,zero_pow (by decide),mul_zero,mul_zero]
  · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact ha.eigenvalues_antitone hn (by simp [Fin.le_def,Fin.val_rev] at hj ⊢; omega)

theorem lower (ha : A.IsSymmetric) (hn : finrank ℂ E = n) (i : Fin n)
    {W : Submodule ℂ E} (hW : finrank ℂ W ≤ i.val)
    {a : ℝ} (h : ∀ v ∈ Wᗮ, a*‖v‖^2 ≤ form A v) :
    a ≤ ha.eigenvalues hn i.rev := by
  let b := ha.eigenvectorBasis hn
  have hk : i.rev.val < finrank ℂ Wᗮ := by
    rw [Fin.val_rev]
    have := W.finrank_add_finrank_orthogonal
    omega
  obtain ⟨v,hv,hne,hz⟩ := skip Wᗮ b hk (fun j => j.castLE i.rev.isLt.le)
  have hpos : 0 < ‖v‖^2 := pow_pos (norm_pos_iff.mpr hne) _
  apply le_of_mul_le_mul_right _ hpos
  apply (h v hv).trans
  rw [expansion ha hn,← b.repr.norm_map v,PiLp.norm_sq_eq_of_L2,mul_sum]
  refine sum_le_sum fun j _ => ?_
  by_cases hj : j.val < i.rev.val
  · have he : b.repr v j = 0 := hz ⟨j.val,hj⟩
    change _ * ‖b.repr v j‖^2 ≤ _ * ‖b.repr v j‖^2
    rw [he,norm_zero,zero_pow (by decide),mul_zero,mul_zero]
  · exact mul_le_mul_of_nonneg_right (ha.eigenvalues_antitone hn (le_of_not_gt hj)) (sq_nonneg _)

end FCI.Level
