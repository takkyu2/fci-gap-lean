module

public import FCI.GaussianMoment

/-!
# Smooth matrix elements of the unprojected Hamiltonian

The occupation basis is independent of twist. Its matrix represents the
full Fock operator including the onsite interaction and chemical shift.
-/

@[expose] public section
noncomputable section
open scoped ContDiff
open Matrix
namespace FCI.Box
open Fock Berry Harmonic _root_.FCI.Frame

theorem freq_smooth {L : ℕ} {x : Twist → ℝ} (hx : ContDiff ℝ ∞ x) (i : Fin L) :
    ContDiff ℝ ∞ (fun t => freq (x t) i) := by
  unfold freq
  fun_prop

theorem chi_smooth {L H : ℕ} (k : Cell L H) (z : Site) :
    ContDiff ℝ ∞ (fun t => chi t k z) := by
  unfold chi cis
  have h₁ := (freq_smooth contDiff_fst k.1).mul (contDiff_const (c := (z.1:ℝ)))
  have h₂ := (freq_smooth contDiff_snd k.2).mul (contDiff_const (c := (z.2:ℝ)))
  exact ((Complex.ofRealCLM.contDiff.comp h₁).mul contDiff_const).cexp.mul
    ((Complex.ofRealCLM.contDiff.comp h₂).mul contDiff_const).cexp

theorem fold_smooth (L H : ℕ) {A : ℝ → ℝ → Two}
    (ha : Smooth (fun t => A t.1 t.2)) : Smooth (fun t => fold L H t A) := by
  rintro ⟨x,i⟩ ⟨y,j⟩
  simp only [fold_entry]
  apply ContDiff.mul contDiff_const
  apply ContDiff.sum
  intro k _
  exact (chi_smooth k _).mul ((ha i j).comp
    ((freq_smooth contDiff_fst k.1).prodMk (freq_smooth contDiff_snd k.2)))

theorem hopping_smooth (L H : ℕ) : Smooth (hopping L H) := fold_smooth L H h_smooth

variable {L H : ℕ}

theorem matrixOf_apply (A : Module.End ℂ (Space L H)) (v : Space L H) :
    matrixOf A *ᵥ ⇑v = ⇑(A v) := by
  have e : Matrix.toEuclideanLin (matrixOf A) = A :=
    Matrix.toEuclideanLin.apply_symm_apply _
  exact congrArg (fun T : Module.End ℂ (Space L H) => ⇑(T v)) e

theorem matrixOf_adj {A : Module.End ℂ (Space L H)} (ha : LinearMap.adjoint A = A) :
    (matrixOf A)ᴴ = matrixOf A := by
  apply Matrix.toEuclideanLin.injective
  rw [toEuclideanLin_conjTranspose_eq_adjoint,matrixOf,LinearEquiv.apply_symm_apply,ha]

theorem physical_smooth {A : Twist → Hopping (Cell L H)} (ha : Smooth A) (μ : ℝ) (N : ℕ) :
    Smooth (fun t => matrixOf (physical (A t) μ N)) := by
  intro i j
  simp only [physical,bare,dΓ,matrixOf,map_sub,map_add,map_sum,map_smul,
    Matrix.sub_apply,Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  apply ContDiff.sub _ contDiff_const
  apply ContDiff.add _ contDiff_const
  exact ContDiff.sum fun x _ => ContDiff.sum fun y _ => (ha x y).mul contDiff_const

theorem parent_smooth (L H : ℕ) (μ : ℝ) (N : ℕ) :
    Smooth (fun t => matrixOf (parent L H t μ N)) :=
  physical_smooth (hopping_smooth L H) μ N

end FCI.Box
