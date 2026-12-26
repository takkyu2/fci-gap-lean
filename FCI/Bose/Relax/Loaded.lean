module

public import FCI.Bose.Relax.Empty

/-!
# Charging each surviving detector to the sites of a test region
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Relax
open Canonical Cap Loss Box Cooling
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {S T : Finset ι} {v : Room ι} {A : Bounded ι}

theorem EmptyOff.touches (h : EmptyOff S v) (p : Cap.Word ι)
    (hn : lowerWord capacity p v ≠ 0) : ∃ i ∈ S, i ∈ Cap.legs p := by
  rcases p with i|⟨i,j⟩
  · exact ⟨i,by_contra fun hi => hn (h i hi).1,by simp [legs]⟩
  refine ⟨j,?_,by simp [legs]⟩
  by_contra hj
  exact hn (by rw [lowerWord,LinearMap.comp_apply,(h j hj).1,map_zero])

theorem EmptyOff.detected (h : EmptyOff S v) (X : Cap.Word ι → ℂ) :
    ‖detect capacity X v‖ ≤ (∑ i ∈ S, loadAt X i) * (capacity * ‖v‖) := by
  unfold Cap.loadAt
  rw [detect_apply,sum_comm,sum_mul]
  refine (norm_sum_le ..).trans (sum_le_sum fun p _ => ?_)
  rw [norm_smul]
  have ha : ∀ i ∈ S, 0 ≤ ‖X p‖ * Cap.touches i p :=
    fun _ _ => mul_nonneg (norm_nonneg _) (touches_nn ..)
  by_cases hn : lowerWord capacity p v = 0
  · rw [hn,norm_zero,mul_zero]
    exact mul_nonneg (sum_nonneg ha) (by positivity)
  obtain ⟨i,hi,he⟩ := h.touches p hn
  have hl := single_le_sum ha hi
  rw [Cap.touches,ite_eq_left he,mul_one] at hl
  exact mul_le_mul hl (word_bound depth_one (complete v) p) (norm_nonneg _) (sum_nonneg ha)

theorem EmptyOff.total {σ : Type} [Fintype σ] {D : σ → Cap.Word ι → ℂ} {T : ℝ}
    (h : EmptyOff S v) (hl : ∀ i, ∑ z, Cap.size (D z)*loadAt (D z) i ≤ T) :
    (∑ z, ‖detect capacity (D z) v‖^2) ≤ S.card*T*(capacity*‖v‖)^2 := by
  refine le_trans (sum_le_sum (g:=fun z => (Cap.size (D z)*(capacity*‖v‖)) *
    ((∑ i ∈ S, Cap.loadAt (D z) i)*(capacity*‖v‖))) fun z _ => ?_) ?_
  · rw [sq]
    exact mul_le_mul (detect_norm depth_one (complete v) _) (h.detected _) (norm_nonneg _)
      (mul_nonneg (size_nn _) (by positivity))
  simp only [mul_mul_mul_comm (Cap.size _) ((capacity:ℝ)*‖v‖),←sq,←sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  simp only [mul_sum]
  rw [sum_comm,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun i _ => hl i

end FCI.Bose.Relax
