module

public import FCI.Shear

/-!
# Sparse packing by three successive shears
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.Routing

abbrev Point := ℕ × ℕ

def Near (r : ℕ) (p q : Point) := Close r p.1 q.1 ∧ Close r p.2 q.2
instance (r : ℕ) (p q : Point) : Decidable (Near r p q) :=
  inferInstanceAs (Decidable (Close r p.1 q.1 ∧ Close r p.2 q.2))

def row (f : ℕ → ℕ) (p : Point) : Point := (p.1 + f p.2,p.2)
def col (g : ℕ → ℕ) (p : Point) : Point := (p.1,p.2 + g p.1)
def moved (f g h : ℕ → ℕ) (p : Point) := row h (col g (row f p))

theorem row_inj (f : ℕ → ℕ) : Function.Injective (row f) := by
  intro i j he
  simp only [row,Prod.mk.injEq] at he
  exact Prod.ext (Nat.add_right_cancel (he.2 ▸ he.1 : i.1 + f j.2 = j.1 + f j.2)) he.2

theorem col_inj (g : ℕ → ℕ) : Function.Injective (col g) := by
  intro i j he
  simp only [col,Prod.mk.injEq] at he
  exact Prod.ext he.1 (Nat.add_right_cancel (he.1 ▸ he.2 : i.2 + g j.1 = j.2 + g j.1))

theorem hit_le (d a b : ℕ) : hit d a b ≤ 1 := by unfold hit; split <;> norm_num

@[simp] theorem hit_self (d a : ℕ) : hit d a a = 1 := by simp [hit,Close]

theorem prob_pos {n : ℕ} (hn : 0 < n) (d : ℕ) : 0 ≤ prob n d := by unfold prob; positivity

def wt (W : Point → ℝ) (i j : Point) := if i = j then 0 else W i

variable {n d : ℕ} {W : Point → ℝ} {s : Finset Point}

theorem wt_pos (h : ∀ i, 0 ≤ W i) (i j : Point) : 0 ≤ wt W i j := by
  unfold wt
  split
  · exact le_rfl
  · exact h _

theorem wt_le (h : ∀ i, 0 ≤ W i) (i j : Point) : wt W i j ≤ W i := by
  unfold wt
  split
  · exact h _
  · exact le_rfl

theorem first_shear (hn : 0 < n) (d : ℕ) (s : Finset Point) (h : ∀ i, 0 ≤ W i) :
    ∃ f : ℕ → ℕ, (∀ t, f t < n) ∧
    ∑ i ∈ s, ∑ j ∈ s, wt W i j * hit d (row f i).1 (row f j).1 ≤
      ((s.card:ℝ) * prob n d + (2*(d:ℝ)+1)) * ∑ i ∈ s, W i := by
  have hp := prob_pos hn d
  obtain ⟨f,hf,he⟩ := shear hn d s Prod.fst Prod.snd (wt W) (fun i _ j _ => wt_pos h i j)
  refine ⟨f,hf,he.trans ?_⟩
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  have hb : ∑ j ∈ s, (if i.2 = j.2 then hit d i.1 j.1 else 0) ≤ 2*(d:ℝ)+1 := by
    rw [← sum_filter]
    have hx : Set.InjOn Prod.fst (↑(s.filter fun j => i.2 = j.2) : Set Point) := by
      intro j hj k hk heq
      exact Prod.ext heq ((mem_filter.mp hj).2.symm.trans (mem_filter.mp hk).2)
    refine le_trans (le_of_eq ?_) (line_count hx d i.1)
    apply sum_congr rfl
    intro j _
    have h' : Close d i.1 j.1 ↔ Close d j.1 i.1 := and_comm
    simp only [hit,h']
  calc
    _ ≤ ∑ j ∈ s, (prob n d + (if i.2 = j.2 then hit d i.1 j.1 else 0)) * W i := by
      apply sum_le_sum
      intro j _
      rw [mul_comm]
      apply mul_le_mul _ (wt_le h i j) (wt_pos h i j)
      · split <;> first | exact add_nonneg hp (hit_nonneg ..) | simpa using hp
      · split <;> simp [hp]
    _ ≤ _ := by
      rw [← sum_mul,sum_add_distrib,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by gcongr) (h i)

def levy (p : ℝ) (d a b : ℕ) := p + if a = b then 0 else hit d a b

theorem levy_pos {p : ℝ} (hp : 0 ≤ p) (d a b : ℕ) : 0 ≤ levy p d a b := by
  apply add_nonneg hp
  split
  · exact le_rfl
  · exact hit_nonneg ..

theorem levy_bound {p : ℝ} (hp : 0 ≤ p) (d a b r t : ℕ) :
    levy p d a b * (if a = b then hit d r t else p) ≤ p^2 + p * hit d a b := by
  by_cases he : a = b
  · simp only [levy,he,ite_true,hit_self,add_zero,mul_one]
    exact (mul_le_of_le_one_right hp (hit_le ..)).trans (le_add_of_nonneg_left (sq_nonneg _))
  · simp only [levy,ite_eq_right he]; exact le_of_eq (by ring)

theorem levy_final {p : ℝ} (hp : 0 ≤ p) {a b r t : ℕ} (d : ℕ) (hne : a = b → r ≠ t) :
    hit d r t * (if r = t then hit d a b else p) ≤ levy p d a b * hit d r t := by
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (hit_nonneg ..)
  unfold levy
  by_cases h : r = t
  · have h' : a ≠ b := fun he => hne he h
    simpa only [ite_eq_left h,ite_eq_right h'] using le_add_of_nonneg_left (a := hit d a b) hp
  · simp only [ite_eq_right h]
    exact le_add_of_nonneg_right (by split; exact le_rfl; exact hit_nonneg ..)

def loss (n d k : ℕ) := (k:ℝ) * (prob n d)^2 +
  prob n d * ((k:ℝ) * prob n d + (2*(d:ℝ)+1))

theorem triple_shear (hn : 0 < n) (d : ℕ) (s : Finset Point) (h : ∀ i, 0 ≤ W i) :
    ∃ f g h : ℕ → ℕ, (∀ t, f t < n) ∧ (∀ t, g t < n) ∧ (∀ t, h t < n) ∧
    ∑ i ∈ s, ∑ j ∈ s, wt W i j *
      (if Near d (moved f g h i) (moved f g h j) then 1 else 0) ≤
      loss n d s.card * ∑ i ∈ s, W i := by
  obtain ⟨f,hf,h₁⟩ := first_shear hn d s h
  let x (i : Point) := (row f i).1
  let p := prob n d
  have hp : 0 ≤ p := prob_pos hn d
  let v (i j : Point) := wt W i j * levy p d (x i) (x j)
  obtain ⟨g,hg,h₂⟩ := shear hn d s Prod.snd x v
    (fun i _ j _ => mul_nonneg (wt_pos h i j) (levy_pos hp ..))
  let y (i : Point) := (col g (row f i)).2
  let u (i j : Point) := wt W i j * hit d (y i) (y j)
  obtain ⟨k,hk,h₃⟩ := shear hn d s x y u
    (fun i _ j _ => mul_nonneg (wt_pos h i j) (hit_nonneg ..))
  refine ⟨f,g,k,hf,hg,hk,?_⟩
  have hfinal (i j : Point) : u i j * (if y i = y j then hit d (x i) (x j) else p) ≤
      v i j * hit d (y i) (y j) := by
    by_cases hij : i = j
    · simp [hij,u,v,wt]
    unfold u v
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (levy_final hp _ fun hx hy =>
      hij (row_inj f (col_inj g (Prod.ext hx hy)))) (wt_pos h i j)
  have hid (i j : Point) : wt W i j *
      (if Near d (moved f g k i) (moved f g k j) then 1 else 0) =
        u i j * hit d (x i + k (y i)) (x j + k (y j)) := by
    change wt W i j * (if Close d (x i + k (y i)) (x j + k (y j)) ∧ Close d (y i) (y j)
      then 1 else 0) = _
    unfold u hit
    split_ifs <;> simp_all only [and_self,not_true_eq_false,mul_zero,mul_one] <;> tauto
  have hb (i j : Point) : v i j * (if x i = x j then hit d i.2 j.2 else p) ≤
      p^2 * W i + p*(wt W i j * hit d (x i) (x j)) := by
    unfold v
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left (levy_bound hp ..) (wt_pos h i j)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left (wt_le h i j) (sq_nonneg p)]
  refine le_trans (le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => hid i j))
    (h₃.trans ((sum_le_sum fun i _ => sum_le_sum fun j _ => hfinal i j).trans
      (h₂.trans ((sum_le_sum fun i _ => sum_le_sum fun j _ => hb i j).trans ?_))))
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  have ht : ∑ i ∈ s, ∑ j ∈ s, wt W i j * hit d (x i) (x j) ≤
      ((s.card:ℝ)*p+(2*(d:ℝ)+1))*∑ i ∈ s, W i := h₁
  change _ ≤ ((s.card:ℝ)*p^2+p*(s.card*p+(2*(d:ℝ)+1))) * _
  linarith only [mul_le_mul_of_nonneg_left ht hp]

end FCI.Routing
