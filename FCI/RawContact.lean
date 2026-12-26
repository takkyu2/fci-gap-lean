module

public import FCI.FourBudget

/-!
# The physical pair is the ordered product of a line with its derivative

The gauge derivative disappears by the square-zero relation. This is
needed at every displacement to recover the Koszul signs.
-/

@[expose] public section
noncomputable section
open Finset Real
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open Hol _root_.FCI.Frame Fock

variable {L H : ℕ} (t : Deformation) (v : Space L H)

theorem single_velocity (x z : ℂ) :
    HasDerivAt (fun s => singleField L H t x s v)
      (shiftAmp x z • mModes L H t (x+z) 1 v +
        (shiftAmp x z * -conj x) • mModes L H t (x+z) 0 v) z := by
  have ha : HasDerivAt (shiftAmp x) (shiftAmp x z * -conj x) z := by
    simpa only [mul_one] using! ((((hasDerivAt_id' z).const_mul (-conj x)).sub_const
      (((‖x‖^2:ℝ):ℂ)/2)).cexp)
  have hh : HasDerivAt (fun s => mModes L H t (x+s) 0 v) (mModes L H t (x+z) 1 v) z := by
    simpa only [one_smul] using! (Jets.single (mRow_diff t) 0 v (x+z)).scomp z
      ((hasDerivAt_id' z).const_add x)
  simpa only [singleField,smul_apply,LinearMap.coe_toContinuousLinearMap',add_comm] using!
    ha.smul hh

theorem single_iter (x : ℂ) (n : ℕ) (w : Space L H) :
    iteratedDeriv n (singleField L H t x) 0 w = dressed L H t x n w := by
  have h := DFunLike.congr_fun (singleField_tay t (L := L) (H := H) x n) w
  simp only [tay,smul_apply,LinearMap.coe_toContinuousLinearMap',uJet,LinearMap.smul_apply] at h
  exact (smul_right_injective _ (inv_ne_zero (fac_ne n))) h

theorem single_value_iter (x : ℂ) (n : ℕ) :
    iteratedDeriv n (fun z => singleField L H t x z v) 0 = dressed L H t x n v := by
  have h := Hol.iter (ContinuousLinearMap.apply ℂ (Space L H) v)
    (singleField_diff t (L := L) (H := H) x) n 0
  exact h.trans (single_iter t x n v)

theorem pairField_as_deriv (x z : ℂ) : pairField t v z x =
    singleField L H t x z (deriv (fun s => singleField L H t x s v) z) := by
  have h : Jets.Anti (mModes L H t (x+z)) := Jets.anti _ _
  rw [(single_velocity t v x z).deriv]
  simp only [pairField,viewed,singleField,smul_apply,LinearMap.coe_toContinuousLinearMap',
    map_add,map_smul,Jets.square h,smul_zero,add_zero,← mul_smul,sq,bx,LinearMap.comp_apply]

theorem pairField_iter (x : ℂ) (p : ℕ) :
    iteratedDeriv p (fun z => pairField t v z x) 0 =
      ∑ a ∈ range (p+1), (p.choose a:ℂ) •
        dressed L H t x a (dressed L H t x (p-a+1) v) := by
  have hd : Differentiable ℂ (fun z => singleField L H t x z v) :=
    fun z => (single_velocity t v x z).differentiableAt
  rw [funext (pairField_as_deriv t v x),iter_apply (singleField_diff t x) hd.deriv]
  refine sum_congr rfl fun i _ => ?_
  rw [← iteratedDeriv_succ',single_value_iter,single_iter]

theorem dressed_all_cont (n : ℕ) {f : ℂ → Space L H} (hf : Continuous f) :
    Continuous (fun x => dressed L H t x n (f x)) := by
  have h := uJet_cont t n hf
  have hh : Continuous (fun x => (n.factorial:ℂ) • uJet L H t x n (f x)) :=
    (continuous_const (y := (n.factorial:ℂ))).smul h
  simpa only [uJet,LinearMap.smul_apply,← mul_smul,mul_inv_cancel₀ (fac_ne n),one_smul] using! hh

end FCI.Box
