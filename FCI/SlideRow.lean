module

public import FCI.SlideJet

/-!
# One-particle matrix for an arbitrary magnetic shift
-/

@[expose] public section
noncomputable section
open Real Finset
open scoped ComplexConjugate
namespace FCI.Box
open Fock Jets _root_.FCI.Frame

variable {L H n : ℕ} {t s : Twist} {u : ℂ} {v : Space L H}

def shiftedRow (t : Twist) (u : ℂ) (i j : Orb (Cell L H)) :=
  (boost i.2)⁻¹ * translationFactor i.1 u *
    (jetRow t i.1 u i.2.val j - (if i.2 = 1 then conj u else 0)*jetRow t i.1 u 0 j)

def slideMatrix (t : Twist) (u : ℂ) : Hopping (Cell L H) :=
  Matrix.of fun i j => shiftedRow t u i j - shiftedRow t 0 i j

theorem shifted_read (t : Twist) (u : ℂ) (x : Cell L H) (i : Fin 2) (v : Space L H) :
    mode (shiftedRow t u (x,i)) v =
      (boost i)⁻¹ • translationFactor x u •
        (localJet t x u i.val v - (if i = 1 then conj u else 0) • localJet t x u 0 v) := by
  simp only [mode_apply,shiftedRow,localJet,jets,jetRow,smul_sub,smul_sum,sub_smul,
    mul_smul,sum_sub_distrib]

theorem shifted_zero (hv : Low t v) (i : Orb (Cell L H)) : mode (shiftedRow t 0 i) v = ann i v := by
  obtain ⟨x,i⟩ := i
  have he : translationFactor x 0 = 1 := by simp [translationFactor,skew,shiftAmp]
  rw [shifted_read,he,one_smul,map_zero,ite_self,zero_smul,sub_zero]
  fin_cases i <;> dsimp only
  · rw [local_base,LinearMap.smul_apply,hv.project]
    exact inv_smul_smul₀ (boost_ne 0) _
  · rw [local_next,LinearMap.smul_apply,hv.project]
    exact inv_smul_smul₀ (boost_ne 1) _

variable [NeZero L] [NeZero H]

theorem shifted_advance (h : Sends L H t s u) (hv : ZeroMode t (n+1) v) (i : Orb (Cell L H)) :
    ann i (slideOp h (n+1) v) = slideOp h n (mode (shiftedRow t u i) v) := by
  obtain ⟨x,i⟩ := i
  have hw := (slideOp_ground h (n+1) v).low
  rw [shifted_read,map_smul,map_smul]
  fin_cases i
  · have he := slide_local h hv x 0
    rw [local_base,LinearMap.smul_apply,hw.project,zero_add] at he
    simp only [Fin.zero_eta,zero_ne_one,ite_false,zero_smul,sub_zero,
      translationFactor,← he,inv_smul_smul₀ (boost_ne _)]
  · have he := slide_local_linear h hv x
    rw [local_next,LinearMap.smul_apply,hw.project] at he
    simp only [Fin.mk_one,ite_true,← he,inv_smul_smul₀ (boost_ne _)]

theorem slide_removal (h : Sends L H t s u) (hv : ZeroMode t (n+1) v) (i : Orb (Cell L H)) :
    ann i (slideOp h (n+1) v) =
    slideOp h n (ann i v) + slideOp h n (mode (slideMatrix t u i) v) := by
  have he : mode (slideMatrix t u i) v =
      mode (shiftedRow t u i) v - mode (shiftedRow t 0 i) v := by
    simp only [slideMatrix,Matrix.of_apply,mode_apply,sub_smul,sum_sub_distrib]
  rw [shifted_advance h hv,he,shifted_zero hv.low,map_sub,add_sub_cancel]

end FCI.Box
