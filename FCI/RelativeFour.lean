module

public import FCI.FourRay

/-!
# Polarization of the charge-four translated contact and spectator pair
-/

@[expose] public section
noncomputable section
open Real
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open _root_.FCI.Frame Fock

variable {L H : ℕ} (t : Deformation) (v : Space L H)

def relativeFour (A B z x : ℂ) :=
  mModes L H t (x+((-A-2*B)/4*z)) 0 (mModes L H t (x+((-A+2*B)/4*z)) 0
    (bx L H t (x+(A/4*z)) v))

def fFour (A B : ℂ) := fourVec t v (A/2) ((-A+2*B)/4) ((-A-2*B)/4)

theorem fFour_diff (A B : ℂ) : Differentiable ℂ (fFour t v A B) :=
  fourVec_diff t v _ _ _

theorem relativeFour_charged (A B z : ℂ) : Charged L H t 4 (relativeFour t v A B z) := by
  constructor
  · exact dyn_diff t 0 (differentiable_id.add_const _) (dyn_diff t 0 (differentiable_id.add_const _)
      ((bx_diff t v).comp (differentiable_id.add_const _)))
  intro x j
  let b := (-A-2*B)/4*z
  let a := (-A+2*B)/4*z
  let s := A/4*z
  have he : twistFactor t L H j (x+b) * (twistFactor t L H j (x+a) *
      twistFactor t L H j (x+s)^2) = twistFactor t L H j x ^ 4 := by
    rw [twist_add,twist_add t L H j x a,twist_add t L H j x s,mul_pow,← Complex.exp_nat_mul]
    generalize twistFactor t L H j x = c
    have hh : Complex.exp (conj (periods L H j)*b) * Complex.exp (conj (periods L H j)*a) *
        Complex.exp ((2:ℕ)*(conj (periods L H j)*s)) = 1 := by
      rw [← Complex.exp_add,← Complex.exp_add]
      unfold a b s
      push_cast
      ring_nf
      exact Complex.exp_zero
    linear_combination c^4 * hh
  rw [relativeFour,relativeFour,add_right_comm x (periods L H j),
    add_right_comm x (periods L H j) a,add_right_comm x (periods L H j) s,shift_zero',shift_zero',
    bx_shift,LinearMap.smul_apply,LinearMap.smul_apply,map_smul,map_smul,map_smul,
    ← mul_smul (twistFactor t L H j (x+a)),← mul_smul,he]

theorem fourVec_center (X Y Z z : ℂ) :
    fourVec t v X Y Z z =
      cm L H 4 (relativeFour t v (X-(Y+Z)) (Y-Z) z) ((X+(Y+Z))/4*z) := by
  have he (x : ℂ) : shiftAmp x (Z*z) * (shiftAmp x (X/2*z)^2 * shiftAmp x (Y*z)) =
      shiftAmp x ((X+(Y+Z))/4*z)^4 := by
    simp only [shiftAmp,← Complex.exp_nat_mul,← Complex.exp_add]
    congr 1
    push_cast
    ring
  unfold fourVec cm
  congr 1
  funext x
  rw [fourRay,triRay,tri,singleField,smul_apply,LinearMap.coe_toContinuousLinearMap',map_smul,
    ← mul_smul,he,viewed,relativeFour,
    show x+(X+(Y+Z))/4*z+(-(X-(Y+Z))-2*(Y-Z))/4*z=x+Z*z by ring,
    show x+(X+(Y+Z))/4*z+(-(X-(Y+Z))+2*(Y-Z))/4*z=x+Y*z by ring,
    show x+(X+(Y+Z))/4*z+(X-(Y+Z))/4*z=x+X/2*z by ring]

theorem fFour_eq (A B z : ℂ) : fFour t v A B z =
    cm L H 4 (relativeFour t v A B z) 0 := by
  rw [fFour,fourVec_center,show A/2-((-A+2*B)/4+(-A-2*B)/4) = A by ring,
    show (-A+2*B)/4-(-A-2*B)/4 = B by ring,
    show (A/2+((-A+2*B)/4+(-A-2*B)/4))/4*z = 0 by ring]

theorem fourVec_inner [NeZero L] [NeZero H] (X Y Z U V W z w : ℂ) :
    ⟪fourVec t v X Y Z z,fourVec t v U V W w⟫_ℂ =
      Complex.exp ((conj (X+(Y+Z))*(U+(V+W))/4)*conj z*w) *
      ⟪fFour t v (X-(Y+Z)) (Y-Z) z,fFour t v (U-(V+W)) (V-W) w⟫_ℂ := by
  rw [fourVec_center,fourVec_center,fFour_eq,fFour_eq,
    (relativeFour_charged t v _ _ z).polarized (relativeFour_charged t v _ _ w)]
  congr 2
  simp only [map_div₀,map_mul,map_ofNat]
  push_cast
  ring

end FCI.Box
