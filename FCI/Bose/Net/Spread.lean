module

public import FCI.Bose.Net.Grid
public import FCI.MeshTest

/-!
# The spectral spread in a common ambient space
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Net

open Box Matrix
open Box.Mesh (Link right up next_x next_y)

section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

variable {C : Module.End ℂ E} {D : Module.End ℂ F} {T : E →ₗ[ℂ] F} {ε : ℝ}

theorem entry (b : OrthonormalBasis (Fin 2) ℂ E) (c : OrthonormalBasis (Fin 2) ℂ F)
    (T : E →ₗ[ℂ] F) (i j : Fin 2) :
    LinearMap.toMatrix b.toBasis c.toBasis T i j = ⟪c i,T (b j)⟫_ℂ := by
  rw [LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis]
  exact c.repr_apply_apply _ _

theorem entry_bound (b : OrthonormalBasis (Fin 2) ℂ E) (c : OrthonormalBasis (Fin 2) ℂ F)
    (h : ∀ v, ‖T v‖ ≤ 2*‖v‖) (i j : Fin 2) :
    ‖LinearMap.toMatrix b.toBasis c.toBasis T i j‖ ≤ 2 := by
  rw [entry]
  refine (norm_inner_le_norm ..).trans ?_
  rw [c.norm_eq_one,one_mul]
  exact (h _).trans_eq (by rw [b.norm_eq_one,mul_one])

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

theorem link_edge (h : Link C D T ε) (hc : C.IsSymmetric) (hd : D.IsSymmetric)
    (he : finrank ℂ E = 2) (hf : finrank ℂ F = 2) :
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

end

variable {k : ℕ} [NeZero k] {ε : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

structure Flat (V : Cell k k → Submodule ℂ E) where
  X : ∀ p, (V p) →ₗ[ℂ] (V (right p))
  Y : ∀ p, (V p) →ₗ[ℂ] (V (up p))
  ω : ℂ
  norm : ‖ω‖ = 1
  flux : ω ^ (k*k) = (-1:ℂ)
  face : ∀ p, (X (up p)).comp (Y p) = ω • (Y (right p)).comp (X p)

theorem Flat.spread {V : Cell k k → Submodule ℂ E} (g : Flat V)
    {C : ∀ p, Module.End ℂ (V p)}
    (hc : ∀ p, (C p).IsSymmetric) (hr : ∀ p, finrank ℂ (V p) = 2)
    (he : 0 < ε) (hx : ∀ p, Link (C p) (C (right p)) (g.X p) ε)
    (hy : ∀ p, Link (C p) (C (up p)) (g.Y p) ε) :
    (hc 0).eigenvalues (hr 0) 0 - (hc 0).eigenvalues (hr 0) 1 ≤ 10000*k*ε := by
  let b (p) := ((hc p).eigenvectorBasis (hr p)).toBasis
  let T p := LinearMap.toMatrix (b p) (b (right p)) (g.X p)
  let U p := LinearMap.toMatrix (b p) (b (up p)) (g.Y p)
  let H : Grid k ε :=
    { val := fun p => (hc p).eigenvalues (hr p)
      X := T
      Y := U
      ω := g.ω
      norm := g.norm
      flux := g.flux
      order := fun p => (hc p).eigenvalues_antitone _
      east := fun p => by rw [next_x]; exact link_edge (hx p) _ _ _ _
      north := fun p => by rw [next_y]; exact link_edge (hy p) _ _ _ _
      faces := fun p => by
        rw [next_y,next_x]
        unfold T U
        rw [← LinearMap.toMatrix_comp,← LinearMap.toMatrix_comp,g.face]
        exact map_smul (LinearMap.toMatrix (b p) (b (up (right p)))) g.ω
          ((g.Y (right p)).comp (g.X p)) }
  exact H.width he


end FCI.Bose.Net
