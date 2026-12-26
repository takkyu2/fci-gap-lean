module

public import FCI.IteratedMean
public import FCI.Supported

/-!
# Resolvent tests in the same finite local neutral algebra
-/

@[expose] public section
noncomputable section
open Real Finset Module MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Flow
open Cooling Level
namespace Resolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {A B H K U : Obs E} {s t c a b M ε η δ : ℝ}
    {V W : Submodule ℂ E} {u v : E}


open Fock

def pencil (A : Obs E) (a b : ℝ) := (b:ℂ) • (1 : Obs E) + Complex.I • centered A a

theorem pencil_coercive (ha : star A = A) (a b : ℝ) (v : E) :
    b*‖v‖ ≤ ‖pencil A a b v‖ := by
  by_cases hv : v = 0
  · simp [hv]
  have hi : (⟪v,centered A a v⟫_ℂ).im = 0 := by
    have hh : conj ⟪v,centered A a v⟫_ℂ = ⟪v,centered A a v⟫_ℂ :=
      (inner_conj_symm _ _).trans ((to_symm (centered_self ha a)) v v)
    have he := congrArg Complex.im hh
    rw [Complex.conj_im] at he
    linarith
  have he : Cooling.val (pencil A a b) v = b*‖v‖^2 := by
    rw [pencil,val_add,val_smul,val_one]
    simp only [Cooling.val,smul_apply,inner_smul_right,Complex.mul_re,Complex.I_re,
      Complex.I_im,hi,zero_mul,mul_zero,sub_zero,add_zero]
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hv)
  rw [show ‖v‖*(b*‖v‖) = b*‖v‖^2 by ring,← he]
  exact (Complex.re_le_norm _).trans (norm_inner_le_norm ..)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : Finset ι} {D : BOp ι}

theorem supported_inverse (hd : Supported S 0 D) (hb : 0 < b)
    (h : ∀ v, b*‖v‖ ≤ ‖D v‖) :
    ∃ B : BOp ι, Supported S 0 B ∧ ‖B‖ ≤ 1 ∧ ∀ v, B (D v) = (b:ℂ) • v := by
  let T := Supported.space S 0
  let F : T →ₗ[ℂ] T :=
    { toFun := fun X => ⟨D*X.val,hd.mul (show Supported S 0 X.val from X.property)⟩
      map_add' := fun X Y => Subtype.ext (mul_add ..)
      map_smul' := fun a X => Subtype.ext (mul_smul_comm ..) }
  have hi : Function.Injective D := by
    intro v w hw
    have he := h (v-w)
    rw [map_sub,hw,sub_self,norm_zero] at he
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right he hb))
  have hf : Function.Injective F := by
    intro X Y he
    exact Subtype.ext (ContinuousLinearMap.ext fun v => hi (DFunLike.congr_fun
      (show D*X.val = D*Y.val from congrArg Subtype.val he) v))
  obtain ⟨X,hx⟩ := LinearMap.injective_iff_surjective.mp hf
    ⟨(b:ℂ) • (1 : BOp ι),(Supported.one S).smul _⟩
  have he (v) : D (X.val v) = (b:ℂ) • v :=
    DFunLike.congr_fun (show D*X.val = (b:ℂ) • (1 : BOp ι) from congrArg Subtype.val hx) v
  refine ⟨X.val,X.property,ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_,fun v => hi ?_⟩
  · intro v
    have hv := h (X.val v)
    rw [he,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb] at hv
    rw [one_mul]
    exact le_of_mul_le_mul_left hv hb
  · rw [he,map_smul]

end Resolution
end FCI.Flow
