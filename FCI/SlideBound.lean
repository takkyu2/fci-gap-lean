module

public import FCI.UnitJet

/-!
# Bounding the displacement matrix, uniformly in the twists
-/

@[expose] public section
noncomputable section
open Real Finset
open scoped ComplexConjugate
namespace FCI.Box
open Fock _root_.FCI.Frame

def boostBound := ∑ i, ‖(boost i)⁻¹‖

theorem boostBound_nn : 0 ≤ boostBound := sum_nonneg fun _ _ => norm_nonneg _

variable {L H : ℕ} [NeZero L] [NeZero H] {t : Twist} {u : ℂ} {C : ℝ}

theorem JetControl.matrix (h : JetControl C) (hu : ‖u‖ ≤ 1)
    (i p : Orb (Cell L H)) :
    ‖slideMatrix t u i p‖ ≤ boostBound * C * (8*((L:ℝ)+H)+3)*‖u‖ := by
  let x := i.1
  let b := if i.2 = 1 then conj u else 0
  have hb : ‖b‖ ≤ ‖u‖ := by unfold b; split <;> simp
  have h₀ : ‖jetRow t x u 0 p‖ ≤ C := (h t x 0 p u hu).1
  have h₁ := (h t x i.2 p u hu).2
  have h₂ := (h t x i.2 p 0 (by simp)).1
  have h₃ : translationFactor x 0 = 1 := by simp [translationFactor,skew,shiftAmp]
  let a := jetRow t x u i.2.val p
  let d := jetRow t x 0 i.2.val p
  let g := translationFactor x u
  let c := jetRow t x u 0 p
  have hd : ‖g*(a-b*c)-d‖ ≤ C*(8*((L:ℝ)+H)+3)*‖u‖ := by
    rw [show g*(a-b*c)-d = g*((a-d)-b*c)+(g-1)*d by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    have he := (mul_le_of_le_one_left (norm_nonneg _) (translation_norm x u)).trans
      (norm_sub_le (a-d) (b*c))
    rw [norm_mul] at he
    have hi := mul_le_mul hb h₀ (norm_nonneg _) (norm_nonneg _)
    have hj := mul_le_mul (translation_error x hu) h₂ (norm_nonneg _)
      (by positivity)
    unfold a b c d g at *
    linarith only [h₁,he,hi,hj]
  have hk : ‖(boost i.2)⁻¹‖ ≤ boostBound :=
    single_le_sum (f := fun j => ‖(boost j)⁻¹‖) (fun _ _ => norm_nonneg _) (mem_univ _)
  simp only [slideMatrix,Matrix.of_apply,shiftedRow,map_zero,ite_self,zero_mul,sub_zero]
  rw [show translationFactor i.1 0 = 1 from h₃,mul_one,mul_assoc,← mul_sub,norm_mul]
  exact (mul_le_mul hk hd (norm_nonneg _) boostBound_nn).trans_eq (by ring)

structure EntryStep (L H : ℕ) (t : Twist) (u : ℂ) (a : ℝ) : Prop where
  nn : 0 ≤ a
  entry : ∀ i j : Orb (Cell L H), ‖slideMatrix t u i j‖ ≤ a

omit [NeZero L] [NeZero H] in
theorem EntryStep.rows {a : ℝ} (h : EntryStep L H t u a) :
    RowStep L H t u (orbitals L H*a) := by
  refine ⟨mul_nonneg (orbitals_nn ..) h.nn,fun i v => ?_⟩
  rw [mode_apply]
  refine (norm_sum_le ..).trans ((sum_le_card_nsmul _ _ (a*‖v‖) fun j _ => ?_).trans_eq ?_)
  · rw [norm_smul]
    exact mul_le_mul (h.entry _ _) (ann_contract _ _) (norm_nonneg _) h.nn
  · rw [nsmul_eq_mul,card_univ,← mul_assoc]
    rfl

theorem JetControl.short {k : ℕ} (h : JetControl C) (hc : 0 ≤ C)
    (hk : 2 ≤ k) (hu : ‖u‖ ≤ 2/k) :
    EntryStep L H t u (boostBound*C*(8*((L:ℝ)+H)+3)*(2/k)) := by
  have hp := boostBound_nn
  have hh : (2:ℝ)/k ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hk)
  exact ⟨by positivity,fun _ _ => (h.matrix (hu.trans hh) _ _).trans
    (mul_le_mul_of_nonneg_left hu (by positivity))⟩

namespace Mesh

theorem dx_size (L H k : ℕ) [NeZero L] [NeZero H] [NeZero k] :
    ‖dx L H k‖ ≤ 2/k := by
  rw [dx_eq,norm_neg,norm_div,Complex.norm_natCast]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [fraction,norm_div,norm_mul,Complex.norm_natCast,Complex.norm_natCast,div_le_iff₀ (by have := NeZero.pos L; have := NeZero.pos H; positivity)]
  have he := lattice_upper (turn L H (0,1))
  simp only [turn,mul_zero,mul_one,Int.natAbs_zero,Int.natAbs_natCast,Nat.cast_zero,zero_add] at he
  simp only [offset,turn,mul_zero,mul_one]
  refine he.trans ?_
  nlinarith [show (1:ℝ) ≤ L by exact_mod_cast NeZero.pos L]

theorem dy_size (L H k : ℕ) [NeZero L] [NeZero H] [NeZero k] :
    ‖dy L H k‖ ≤ 2/k := by
  rw [dy_eq,norm_div,Complex.norm_natCast]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [fraction,norm_div,norm_mul,Complex.norm_natCast,Complex.norm_natCast,div_le_iff₀ (by have := NeZero.pos L; have := NeZero.pos H; positivity)]
  have he := lattice_upper (turn L H (1,0))
  simp only [turn,mul_zero,mul_one,Int.natAbs_zero,Int.natAbs_natCast,Nat.cast_zero,add_zero] at he
  simp only [offset,turn,mul_zero,mul_one]
  refine he.trans ?_
  nlinarith [show (1:ℝ) ≤ H by exact_mod_cast NeZero.pos H]

end Mesh
end FCI.Box
