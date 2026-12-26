module

public import FCI.SlideBound
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# A commuting endomorphism of a three-dimensional Weyl pair
-/

@[expose] public section
noncomputable section
open Module
namespace FCI.Box
variable {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    {X Y T : Module.End ℂ E}

theorem invariant_three (hx : Function.Injective X) (hy : Function.Injective Y)
    (h : X.comp Y = cubeRoot • Y.comp X) (S : Submodule ℂ E)
    (h₁ : ∀ v ∈ S, X v ∈ S) (h₂ : ∀ v ∈ S, Y v ∈ S) :
    3 ∣ finrank ℂ S := by
  have he : (X.restrict h₁).comp (Y.restrict h₂) =
      cubeRoot • (Y.restrict h₂).comp (X.restrict h₁) := by
    apply LinearMap.ext
    intro v
    exact Subtype.ext (LinearMap.congr_fun h v.val)
  exact cube_order (det_commutator (fun _ _ h => Subtype.ext (hx (congrArg Subtype.val h)))
    (fun _ _ h => Subtype.ext (hy (congrArg Subtype.val h))) he)

theorem schur_three (hr : finrank ℂ E = 3)
    (hx : Function.Injective X) (hy : Function.Injective Y)
    (h : X.comp Y = cubeRoot • Y.comp X)
    (ht : ∀ v, T (X v) = X (T v)) (ht' : ∀ v, T (Y v) = Y (T v)) :
    ∃ z : ℂ, ∀ v, T v = z • v := by
  have : Nontrivial E := finrank_pos_iff.mp (hr.symm ▸ (by decide : 0 < 3))
  obtain ⟨z,hz⟩ := T.exists_eigenvalue
  let S := T.eigenspace z
  have hs := invariant_three hx hy h S (fun v hv =>
    Module.End.mem_eigenspace_iff.mpr (by rw [ht,Module.End.mem_eigenspace_iff.mp hv,map_smul]))
    (fun v hv => Module.End.mem_eigenspace_iff.mpr
      (by rw [ht',Module.End.mem_eigenspace_iff.mp hv,map_smul]))
  obtain ⟨w,hw,hw'⟩ := hz.exists_hasEigenvector
  have hne : Nontrivial S := nontrivial_of_ne ⟨w,hw⟩ 0
    (fun he => hw' (congrArg Subtype.val he))
  have hp : 0 < finrank ℂ S := finrank_pos_iff.mpr hne
  have he : S = ⊤ := Submodule.eq_top_of_finrank_eq (by have := S.finrank_le; omega)
  exact ⟨z,fun v => Module.End.mem_eigenspace_iff.mp (show v ∈ S by rw [he]; trivial)⟩

end FCI.Box
