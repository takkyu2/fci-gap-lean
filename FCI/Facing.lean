module

public import FCI.Twin

/-!
# The first transverse derivative is the second pair, with positive sign
-/

@[expose] public section
noncomputable section
open Real
namespace FCI.Box
open Hol _root_.FCI.Frame Fock Jets

variable {L H : ℕ} (t : Deformation) (v : Space L H)

def facing (b z : ℂ) := viewed 4 (relativeFour t v 1 b z) 0

theorem facing_cont {X : Type*} [TopologicalSpace X]
    {f g h : X → ℂ} (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun y => facing t v (f y) (g y) (h y)) := by
  simp only [facing,viewed_origin,relativeFour]
  exact ((Complex.continuous_ofReal.comp (env_cont.comp hh)).pow 4).smul
    (dyn_cont t 0 (by fun_prop) (dyn_cont t 0 (by fun_prop)
      ((bx_diff t v).continuous.comp (by fun_prop))))

theorem facing_diff (z x : ℂ) : Differentiable ℂ (fun b => facing t v b z x) := by
  simp only [facing,viewed_origin,relativeFour]
  exact (dyn_diff t 0 (by fun_prop) (dyn_diff t 0 (by fun_prop)
    (differentiable_const _))).const_smul ((envelopeAt x:ℂ)^4)

theorem facing_deriv (z x : ℂ) : HasDerivAt (fun b => facing t v b z x)
    (z • viewed 4 (twin t v z) 0 x) 0 := by
  have ha : HasDerivAt (fun b : ℂ => x+(-1-2*b)/4*z) (-z/2) 0 := by
    convert! (((((hasDerivAt_id' (0:ℂ)).const_mul 2).const_sub (-1)).div_const 4).mul_const z).const_add x using 1
    ring
  have hb : HasDerivAt (fun b : ℂ => x+(-1+2*b)/4*z) (z/2) 0 := by
    convert! (((((hasDerivAt_id' (0:ℂ)).const_mul 2).const_add (-1)).div_const 4).mul_const z).const_add x using 1
    ring
  let w := bx L H t (x+z/4) v
  have he := ((derivative_mode (mRow_diff t (L := L) (H := H)) 0 _).scomp 0 ha).clm_apply
    ((single (mRow_diff t) 0 w _).scomp 0 hb)
  have hu : Anti (mModes L H t (x+ -z/4)) := anti _ _
  simp only [facing,viewed_origin,relativeFour,show 1/4*z=z/4 by ring,twin]
  simp only [Function.comp_apply,mul_zero,sub_zero,add_zero,show (-1:ℂ)/4*z = -z/4 by ring,
    smul_apply,LinearMap.coe_toContinuousLinearMap',map_smul] at he
  refine (he.const_smul ((envelopeAt x:ℂ)^4)).congr_deriv ?_
  let a := mModes L H t (x+ -z/4)
  change (envelopeAt x:ℂ)^4 • ((-z/2) • a 1 (a 0 w)+(z/2) • a 0 (a 1 w)) =
    z • (envelopeAt x:ℂ)^4 • a 0 (a 1 w)
  have hh : a 1 (a 0 w) = -a 0 (a 1 w) := hu 1 0 w
  rw [hh]
  module

theorem fFour_joint : Continuous (Function.uncurry (fFour t v 1)) := by
  change Continuous (fun p : ℂ × ℂ => fFour t v 1 p.1 p.2)
  simp only [fFour_eq,cm]
  exact pack_cont L H (f := fun p : ℂ × ℂ => facing t v p.1 p.2)
    (facing_cont t v (continuous_fst.comp continuous_fst)
      (continuous_snd.comp continuous_fst) continuous_snd)

theorem fFour_b_diff (z : ℂ) : Differentiable ℂ (fun b => fFour t v 1 b z) := by
  simp only [fFour_eq,cm]
  exact pack_diff L H (f := fun b => facing t v b z)
    (facing_cont t v continuous_fst continuous_const continuous_snd) (facing_diff t v z)

theorem fFour_b_first (z : ℂ) :
    tay (fun b => fFour t v 1 b z) 1 = z • twinVec t v z := by
  have hc := viewed_cont 4 (twin_charged t v z).entire.continuous 0
  have hd := pack_derivative L H (f := fun b => facing t v b z)
    (facing_cont t v continuous_fst continuous_const continuous_snd)
    (facing_diff t v z) (g := fun x => z • viewed 4 (twin t v z) 0 x) (hc.const_smul z) (facing_deriv t v z)
  rw [pack_smul L H hc] at hd
  simp only [tay,Nat.factorial_one,Nat.cast_one,inv_one,one_smul,iteratedDeriv_one,
    fFour_eq,cm]
  exact hd.deriv

end FCI.Box
