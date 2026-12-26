module

public import FCI.MeshWidth

/-!
# Passing from physical matrix elements to a mesh edge
-/

@[expose] public section
noncomputable section
open Module Matrix
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box.Mesh

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

structure Link (C : Module.End ℂ E) (D : Module.End ℂ F) (T : E →ₗ[ℂ] F) (ε : ℝ) : Prop where
  upper : ∀ v, ‖T v‖ ≤ 2*‖v‖
  lower : ∀ v, ‖v‖ ≤ 2*‖T v‖
  matrix : ∀ v w, ‖v‖ = 1 → ‖w‖ = 1 → ‖⟪D w,T v⟫_ℂ-⟪w,T (C v)⟫_ℂ‖ ≤ ε

variable {C : Module.End ℂ E} {D : Module.End ℂ F} {T : E →ₗ[ℂ] F} {ε : ℝ}

theorem entry (b : OrthonormalBasis (Fin 3) ℂ E) (c : OrthonormalBasis (Fin 3) ℂ F)
    (T : E →ₗ[ℂ] F) (i j : Fin 3) :
    LinearMap.toMatrix b.toBasis c.toBasis T i j = ⟪c i,T (b j)⟫_ℂ := by
  rw [LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis]
  exact c.repr_apply_apply _ _

theorem entry_bound (b : OrthonormalBasis (Fin 3) ℂ E) (c : OrthonormalBasis (Fin 3) ℂ F)
    (h : ∀ v, ‖T v‖ ≤ 2*‖v‖) (i j : Fin 3) :
    ‖LinearMap.toMatrix b.toBasis c.toBasis T i j‖ ≤ 2 := by
  rw [entry]
  refine (norm_inner_le_norm ..).trans ?_
  rw [c.norm_eq_one,one_mul]
  exact (h _).trans_eq (by rw [b.norm_eq_one,mul_one])

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

theorem Link.edge (h : Link C D T ε) (hc : C.IsSymmetric) (hd : D.IsSymmetric)
    (he : finrank ℂ E = 3) (hf : finrank ℂ F = 3) :
    Edge (hc.eigenvalues he) (hd.eigenvalues hf)
      (LinearMap.toMatrix (hc.eigenvectorBasis he).toBasis (hd.eigenvectorBasis hf).toBasis T) ε := by
  let b := hc.eigenvectorBasis he
  let c := hd.eigenvectorBasis hf
  have hi : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    have hh := h.lower v
    rw [hv,norm_zero,mul_zero] at hh
    exact norm_eq_zero.mp (hh.antisymm (norm_nonneg v))
  let e := LinearEquiv.ofBijective T
    ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (he.trans hf.symm)).mp hi⟩
  refine ⟨entry_bound b c h.upper,
    ⟨LinearMap.toMatrix c.toBasis b.toBasis e.symm.toLinearMap,?_,entry_bound c b ?_⟩,?_⟩
  · rw [← LinearMap.toMatrix_comp,show e.symm.toLinearMap.comp T = LinearMap.id from
      LinearMap.ext (fun v => e.symm_apply_apply v),LinearMap.toMatrix_id]
  · intro v
    have hh := h.lower (e.symm v)
    change ‖e.symm v‖ ≤ 2*‖e (e.symm v)‖ at hh
    rwa [e.apply_symm_apply] at hh
  · intro i j
    have hh := h.matrix (b j) (c i) (b.norm_eq_one _) (c.norm_eq_one _)
    unfold b c at hh
    rw [hd.apply_eigenvectorBasis,hc.apply_eigenvectorBasis,map_smul,
      inner_smul_left,inner_smul_right,RCLike.conj_ofReal,← sub_mul,norm_mul,
      ← RCLike.ofReal_sub,RCLike.norm_ofReal] at hh
    rw [entry]
    exact hh

end FCI.Box.Mesh
