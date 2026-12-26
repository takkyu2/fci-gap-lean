module

public import FCI.Supported

/-!
# Physical matrix units and the charge-graded CAR algebra
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.Fock
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def matrixUnit (s t : Finset ι) : Op ι where
  toFun v := WithLp.toLp 2 fun u => if u = s then v t else 0
  map_add' v w := by
    apply PiLp.ext
    intro u
    by_cases h : u = s <;> simp [h]
  map_smul' c v := by
    apply PiLp.ext
    intro u
    by_cases h : u = s <;> simp [h]

theorem unit_at (s t : Finset ι) (v : State ι) (u : Finset ι) :
    matrixUnit s t v u = if u = s then v t else 0 := rfl

theorem Body.vacuum : Body (univ : Finset ι) 0 (matrixUnit ∅ ∅) := by
  have aux (S : Finset ι) : ∃ X : Op ι, Body univ 0 X ∧
      ∀ v u, X v u = if Disjoint S u then v u else 0 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨LinearMap.id,.one,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨X,hX,he⟩ := ih
      have hb : Body (univ : Finset ι) 0 (LinearMap.id + (-1:ℂ) • occ i) :=
        .add .one (.smul _ (.occupation (mem_univ i)))
      refine ⟨_,hb.comp hX,fun v u => ?_⟩
      by_cases hu : i ∈ u <;>
        simp [occ_at,disjoint_insert_left,hu,he]
  obtain ⟨X,hX,he⟩ := aux univ
  have hh : X = matrixUnit ∅ ∅ := by
    apply LinearMap.ext
    intro v
    apply PiLp.ext
    intro u
    rw [he,unit_at]
    by_cases hu : u = ∅ <;> simp [hu]
    intro hd
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hu
    exact (disjoint_left.mp hd (mem_univ i) hi).elim
  rwa [← hh]

theorem unit_left (s t : Finset ι) {i : ι} (hi : i ∉ s) :
    matrixUnit (insert i s) t = phase i s • (create i).comp (matrixUnit s t) := by
  apply LinearMap.ext
  intro v
  apply PiLp.ext
  intro u
  rw [unit_at,LinearMap.smul_apply,LinearMap.comp_apply,PiLp.smul_apply,smul_eq_mul,
    create_at,unit_at]
  by_cases he : u = insert i s
  · subst u
    simp [erase_insert hi,phase_insert hi,← mul_assoc]
  · rw [ite_eq_right he]
    split
    next hu =>
      rw [ite_eq_right (show u.erase i ≠ s from fun h => he (by rw [← h,insert_erase hu])),
        mul_zero,mul_zero]
    · rw [mul_zero]

theorem unit_right (s t : Finset ι) {i : ι} (hi : i ∉ t) :
    matrixUnit s (insert i t) = phase i t • (matrixUnit s t).comp (ann i) := by
  apply LinearMap.ext
  intro v
  apply PiLp.ext
  intro u
  simp only [unit_at,LinearMap.smul_apply,LinearMap.comp_apply,PiLp.smul_apply,smul_eq_mul,ann_at,
    ite_eq_right hi]
  split <;> simp [← mul_assoc]

theorem Body.unit (s t : Finset ι) :
    Body univ ((t.card:ℤ)-s.card) (matrixUnit s t) := by
  induction s using Finset.induction_on with
  | empty =>
    induction t using Finset.induction_on with
    | empty => simpa using (Body.vacuum (ι := ι))
    | @insert i t hi ih =>
      rw [unit_right _ _ hi,card_insert_of_notMem hi]
      convert Body.smul (phase i t) (ih.comp (.lower (mem_univ i))) using 1
      omega
  | @insert i s hi ih =>
    rw [unit_left _ _ hi,card_insert_of_notMem hi]
    convert Body.smul (phase i s) ((Body.raise (mem_univ i)).comp ih) using 1
    omega

end FCI.Fock
