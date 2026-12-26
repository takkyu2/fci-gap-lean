module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.Ring.Fin
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Averaging integer shears, including pairs on the same line
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.Routing

open scoped Fin.CommRing
variable {ι : Type} {n : ℕ}

def Close (d a b : ℕ) := a ≤ b+d ∧ b ≤ a+d
instance (d a b : ℕ) : Decidable (Close d a b) :=
  inferInstanceAs (Decidable (a ≤ b+d ∧ b ≤ a+d))

def hit (d a b : ℕ) : ℝ := if Close d a b then 1 else 0

@[simp] theorem hit_add (d a b t : ℕ) : hit d (a+t) (b+t) = hit d a b := by
  have h : Close d (a+t) (b+t) ↔ Close d a b := by unfold Close; omega
  simp only [hit,h]

theorem hit_nonneg (d a b : ℕ) : 0 ≤ hit d a b := by unfold hit; split <;> norm_num

theorem line_count {s : Finset ι} {x : ι → ℕ} (hx : Set.InjOn x (s : Set ι))
    (d b : ℕ) : ∑ i ∈ s, hit d (x i) b ≤ 2*(d:ℝ)+1 := by
  unfold hit
  rw [sum_boole]
  have h : #(s.filter fun i => Close d (x i) b) ≤ #(Icc b (b+2*d)) := by
    apply card_le_card_of_injOn (fun i => x i + d)
    · intro i hi
      have ht := (mem_filter.mp hi).2
      unfold Close at ht
      exact mem_Icc.mpr (by dsimp; omega)
    · intro i hi j hj hij
      exact hx (mem_filter.mp hi).1 (mem_filter.mp hj).1 (Nat.add_right_cancel hij)
  rw [Nat.card_Icc] at h
  exact_mod_cast (show #(s.filter fun i => Close d (x i) b) ≤ 2*d+1 by omega)

def prob (n d : ℕ) : ℝ := (2*(d:ℝ)+1)/n

variable {κ : Type} [DecidableEq κ] [Fintype κ]

theorem pair_sum [NeZero n] (d a b : ℕ) {i j : κ} (hne : i ≠ j) :
    ∑ f : κ → Fin n, hit d (a+(f i).val) (b+(f j).val) ≤
      ∑ _f : κ → Fin n, prob n d := by
  let w := fun f : κ → Fin n => hit d (a+(f i).val) (b+(f j).val)
  let bump : Fin n → κ → Fin n := fun t k => if k = i then t else 0
  have hs (f : κ → Fin n) : ∑ t : Fin n, w (f+bump t) ≤ 2*(d:ℝ)+1 := by
    have he : (∑ t : Fin n, w (f+bump t)) = ∑ t : Fin n, hit d (a+t.val) (b+(f j).val) := by
      apply Fintype.sum_equiv (Equiv.addLeft (f i))
      intro t
      simp [w,bump,hne.symm]
    rw [he]
    apply line_count
    exact fun _ _ _ _ h => Fin.ext (Nat.add_left_cancel h)
  have h : (n:ℝ) * (∑ f, w f) ≤ ∑ _f : κ → Fin n, (2*(d:ℝ)+1) := by
    calc
      _ = ∑ _t : Fin n, ∑ f, w f := by simp
      _ = ∑ t : Fin n, ∑ f, w (f+bump t) :=
        sum_congr rfl fun t _ => (Equiv.sum_comp (Equiv.addRight (bump t)) w).symm
      _ ≤ _ := by rw [sum_comm]; exact sum_le_sum fun f _ => hs f
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (NeZero.pos n) : (0:ℝ) < n)
  conv_rhs => rw [mul_sum]
  refine h.trans (sum_le_sum ?_)
  intro f _
  rw [prob,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n))]

/-- Each row receives a single offset. No independence is assumed within a row. -/
theorem shear {n : ℕ} (hn : 0 < n) (d : ℕ) (s : Finset ι) (x y : ι → ℕ)
    (w : ι → ι → ℝ) (hw : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ w i j) :
    ∃ f : ℕ → ℕ, (∀ z, f z < n) ∧
    ∑ i ∈ s, ∑ j ∈ s, w i j * hit d (x i + f (y i)) (x j + f (y j)) ≤
      ∑ i ∈ s, ∑ j ∈ s, w i j * (if y i = y j then hit d (x i) (x j) else prob n d) := by
  let : NeZero n := ⟨hn.ne'⟩
  let k := s.image y
  let off (f : k → Fin n) (z : ℕ) := if h : z ∈ k then (f ⟨z,h⟩).val else 0
  let W (f : k → Fin n) (i j : ι) := w i j * hit d (x i + off f (y i)) (x j + off f (y j))
  let V (i j : ι) := w i j * (if y i = y j then hit d (x i) (x j) else prob n d)
  have pair (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) :
      ∑ f, W f i j ≤ ∑ _f : k → Fin n, V i j := by
    by_cases he : y i = y j
    · simp only [W,V,he,ite_true,hit_add,le_refl]
    have hi' : y i ∈ k := mem_image_of_mem _ hi
    have hj' : y j ∈ k := mem_image_of_mem _ hj
    have hk : (⟨y i,hi'⟩ : k) ≠ ⟨y j,hj'⟩ := fun h => he (congrArg Subtype.val h)
    simp only [W,V,off,dite_eq_left hi',dite_eq_left hj',ite_eq_right he,← mul_sum]
    exact mul_le_mul_of_nonneg_left (pair_sum d (x i) (x j) hk) (hw i hi j hj)
  have h : ∑ f, ∑ i ∈ s, ∑ j ∈ s, W f i j ≤ ∑ _f : k → Fin n, ∑ i ∈ s, ∑ j ∈ s, V i j := by
    conv_lhs => rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_le_sum fun i hi => ?_
    conv_lhs => rw [sum_comm]
    conv_rhs => rw [sum_comm]
    exact sum_le_sum (pair i hi)
  obtain ⟨f,_,hf⟩ := exists_le_of_sum_le univ_nonempty h
  refine ⟨off f,?_,hf⟩
  intro z
  dsimp [off]
  split
  · exact Fin.isLt _
  · exact hn

end FCI.Routing
