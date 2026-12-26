module

public import FCI.RowSpace

/-!
# Exact contractions with a one-body projector
-/

@[expose] public section
noncomputable section
open Finset Matrix
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Fock
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℂ}

theorem mode_create (f : ι → ℂ) (i : ι) (v : State ι) :
    mode f (create i v) + create i (mode f v) = f i • v := by
  simp only [mode_apply,map_sum,map_smul,← sum_add_distrib,← smul_add,ann_create]
  simp

theorem mode_lift (f : ι → ℂ) (P : Matrix ι ι ℂ) (v : State ι) :
    mode f (dΓ P v) = dΓ P (mode f v) + mode (f ᵥ* P) v := by
  have he : mode (f ᵥ* P) v = ∑ i, f i • mode (P i) v := by
    simp only [mode_apply,vecMul,dotProduct,sum_smul,smul_sum,mul_smul]
    rw [sum_comm]
  rw [he,dΓ_rows,dΓ_rows,map_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mode_mode (P i),map_neg,add_comm,← sub_eq_add_neg,eq_sub_iff_add_eq]
  exact mode_create f i _

theorem Projector.lower (hp : Projector P) (i : ι) (v : State ι) :
    mode (P i) (dΓ P v) = dΓ P (mode (P i) v) + mode (P i) v := by
  have hh : P i ᵥ* P = P i := congrFun hp.idem i
  rw [mode_lift,hh]

theorem gram_inner {κ : Type*} [Fintype κ] (B : Matrix κ ι ℂ) (v w : State ι) :
    ⟪v,dΓ (Bᴴ * B) w⟫_ℂ = ∑ i, ⟪mode (B i) v,mode (B i) w⟫_ℂ := by
  simp only [dΓ,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,
    inner_sum,inner_smul_right,← ann_inner]
  simp only [mode_apply,sum_inner]
  simp only [inner_sum,inner_smul_left,inner_smul_right,
    Matrix.mul_apply,conjTranspose_apply,starRingEnd_apply,sum_mul,mul_assoc]
  rw [sum_comm (s := (univ : Finset κ))]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem Projector.inner (hp : Projector P) (v w : State ι) :
    ⟪v,dΓ P w⟫_ℂ = ∑ i, ⟪mode (P i) v,mode (P i) w⟫_ℂ := by
  have hh := gram_inner P v w
  rwa [hp.symm,hp.idem] at hh

theorem Projector.square (hp : Projector P) (v : State ι) :
    ‖dΓ P v‖^2 = energy (dΓ P) v + ∑ i, energy (dΓ P) (mode (P i) v) := by
  have hs : (dΓ P).IsSymmetric := Level.symm (by rw [dΓ_adj,hp.symm])
  have he (w : State ι) : (⟪w,w⟫_ℂ).re = ‖w‖^2 :=
    (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) w).symm
  rw [← he,hs,hp.inner,hp.count,Complex.re_sum,add_comm,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [hp.lower,inner_add_right,Complex.add_re,he,energy]

end FCI.Fock
