module

public import FCI.SlideOp

/-!
# The displacement of the first two local jets
-/

@[expose] public section
noncomputable section
open Real Finset
open scoped ComplexConjugate
namespace FCI.Box
open Fock Jets _root_.FCI.Frame
variable {L H n : ℕ} {t s : Twist} {u : ℂ} {v : Space L H}

theorem center_amp (t : Twist) (x : Cell L H) (z : ℂ) (v : Space L H) :
    shiftAmp (Z (loc x)) z • oneRow t v (z+Z (loc x)) =
      (parity (loc x):ℂ) • localJet t x z 0 v := by
  have he (i) : shiftAmp (Z (loc x)) z * row t i (z+Z (loc x)) =
      parity (loc x) * localRow t x i z := by
    rw [shift_row,gauge,localRow,shiftAmp,
      show -conj (Z (loc x))*z-((‖Z (loc x)‖^2:ℝ):ℂ)/2 =
        -(conj (Z (loc x))*z+((‖Z (loc x)‖^2:ℝ):ℂ)/2) by ring,Complex.exp_neg]
    field_simp
  simp only [oneRow,modes,localJet,jets,iteratedDeriv_zero,mode_apply,smul_sum,← mul_smul,he]

theorem amp_swap (x u z : ℂ) :
    shiftAmp x z * shiftAmp u (z+x) =
      Complex.exp (skew x u) * shiftAmp u z * shiftAmp x (z+u) := by
  rw [mul_assoc,amp_product,amp_product,phase_flip x u,add_comm x u,mul_assoc]

variable [NeZero L] [NeZero H]

theorem slide_local (h : Sends L H t s u) (hv : ZeroMode t (n+1) v)
    (x : Cell L H) (z : ℂ) :
    localJet s x z 0 (slideOp h (n+1) v) =
      (Complex.exp (skew (Z (loc x)) u) * shiftAmp u z) •
        slideOp h n (localJet t x (z+u) 0 v) := by
  apply smul_right_injective _ (show (parity (loc x):ℂ) ≠ 0 by unfold parity; split <;> simp)
  dsimp only
  rw [← center_amp,slideOp_first h hv,← mul_smul,amp_swap,add_right_comm z, mul_smul,
    smul_comm (parity (loc x):ℂ),← map_smul,center_amp,map_smul]

def translationFactor (x : Cell L H) (u : ℂ) :=
  Complex.exp (skew (Z (loc x)) u) * shiftAmp u 0

theorem slide_local_linear (h : Sends L H t s u) (hv : ZeroMode t (n+1) v)
    (x : Cell L H) :
    localJet s x 0 1 (slideOp h (n+1) v) =
      translationFactor x u •
        slideOp h n (localJet t x u 1 v - conj u • localJet t x u 0 v) := by
  have he : HasDerivAt (shiftAmp u) (-conj u * shiftAmp u 0) 0 := by
    unfold shiftAmp
    simpa only [mul_one,one_mul,mul_comm] using!
      ((((hasDerivAt_id' (0:ℂ)).const_mul (-conj u)).sub_const
        (((‖u‖^2:ℝ):ℂ)/2)).cexp)
  let T := LinearMap.toContinuousLinearMap (slideOp h n)
  have ht := (T.hasFDerivAt.comp_hasDerivAt (0:ℂ)
    ((single (local_diff t x) 0 v (0+u)).scomp 0 ((hasDerivAt_id' (0:ℂ)).add_const u)))
  have hx := (he.const_mul (Complex.exp (skew (Z (loc x)) u))).smul ht
  have hd := single (local_diff s x) 0 (slideOp h (n+1) v) 0
  change HasDerivAt (fun z => localJet s x z 0 (slideOp h (n+1) v)) _ _ at hd
  simp only [slide_local h hv] at hd
  refine (hd.unique hx).trans ?_
  simp only [Function.comp_def,zero_add,one_smul,translationFactor,T,
    LinearMap.coe_toContinuousLinearMap',map_sub,map_smul,smul_sub,← mul_smul,localJet]
  module

end FCI.Box
