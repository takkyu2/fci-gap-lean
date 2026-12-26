module

public import FCI.TripleShear

/-!
# Block multiplicities and a one-sided margin for moving strips
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.Routing

open scoped Fin.CommRing
variable {ι : Type} {n w : ℕ}

theorem select_blocks (hn : 0 < n) (d : ℕ) (s : Finset ι) (a : ι → Point) :
    ∃ f g h : ℕ → ℕ, (∀ z, f z < n) ∧ (∀ z, g z < n) ∧ (∀ z, h z < n) ∧
    ∃ t ⊆ s, (s.card:ℝ) - t.card ≤ loss n d (s.image a).card * s.card ∧
    ∀ i ∈ t, ∀ j ∈ t, a i ≠ a j → ¬Near d (moved f g h (a i)) (moved f g h (a j)) := by
  classical
  let u := s.image a
  let W := fun b => ((s.filter fun i => a i = b).card:ℝ)
  have hW (b) : 0 ≤ W b := Nat.cast_nonneg _
  have hw : ∑ b ∈ u, W b = s.card := by
    unfold W
    rw [← Nat.cast_sum]
    exact congrArg Nat.cast (card_eq_sum_card_fiberwise
      (show Set.MapsTo a ↑s ↑u from fun i hi => mem_image_of_mem _ hi)).symm
  obtain ⟨f,g,h,hf,hg,hh,he⟩ := triple_shear hn d u hW
  rw [hw] at he
  let z := moved f g h
  let ok (b : Point) := ∀ c ∈ u, b ≠ c → ¬Near d (z b) (z c)
  refine ⟨f,g,h,hf,hg,hh,s.filter (fun i => ok (a i)),filter_subset _ _,?_,?_⟩
  · have hid : ((s.filter (fun i => ok (a i))).card:ℝ) =
        ∑ b ∈ u, if ok b then W b else 0 := by
      have hb := sum_fiberwise_of_maps_to' (s := s) (t := u) (g := a)
        (fun i hi => mem_image_of_mem _ hi) (fun b => if ok b then (1:ℝ) else 0)
      simp only [sum_const,nsmul_eq_mul, sum_boole,mul_ite,mul_one,mul_zero] at hb
      exact hb.symm
    rw [hid]
    refine le_trans ?_ he
    conv_lhs => rw [← hw,← sum_sub_distrib]
    refine sum_le_sum fun b _ => ?_
    have hs (c) (_ : c ∈ u) : 0 ≤ wt W b c * (if Near d (z b) (z c) then 1 else 0) :=
      mul_nonneg (wt_pos hW b c) (by split <;> norm_num)
    by_cases hy : ok b
    · rw [ite_eq_left hy,sub_self]
      exact sum_nonneg hs
    · unfold ok at hy
      push Not at hy
      obtain ⟨c,hc,hne,hnear⟩ := hy
      have hy : ¬ok b := fun ho => ho _ hc hne hnear
      rw [ite_eq_right hy,sub_zero]
      refine le_trans ?_ (single_le_sum hs hc)
      simp [wt,hne,hnear]
  · intro i hi j hj hne
    exact (mem_filter.mp hi).2 _ (mem_image_of_mem _ (mem_filter.mp hj).1) hne

theorem strip_count [NeZero w] (m a : ℕ) :
    ∑ r : Fin w, (if (a+r.val)%w < m then (1:ℝ) else 0) ≤ m := by
  have he : (∑ r : Fin w, (if (a+r.val)%w < m then (1:ℝ) else 0)) =
      ∑ r : Fin w, (if r.val < m then (1:ℝ) else 0) := by
    apply Fintype.sum_equiv (Equiv.addLeft (a : Fin w))
    intro t
    simp [Fin.val_add,Fin.val_natCast,Nat.mod_add_mod]
  rw [he,sum_boole]
  have hs : #(univ.filter fun r : Fin w => r.val < m) ≤ #(range m) :=
    card_le_card_of_injOn Fin.val (fun _ hr => mem_range.mpr (mem_filter.mp hr).2)
      fun _ _ _ _ h => Fin.ext h
  rw [card_range] at hs
  exact Nat.cast_le.mpr hs

theorem strip (hw : 0 < w) (m : ℕ) (s : Finset ι) (x : ι → ℕ) :
    ∃ r < w, ∃ t ⊆ s, (s.card:ℝ) - t.card ≤ (m:ℝ)/w*s.card ∧
      ∀ i ∈ t, m ≤ (x i+r)%w := by
  let : NeZero w := ⟨hw.ne'⟩
  let bad (r : Fin w) (i : ι) := (x i+r.val)%w < m
  let c (r : Fin w) := ((s.filter (bad r)).card:ℝ)
  have hb : ∑ r, c r ≤ ∑ _r : Fin w, (m:ℝ)/w*s.card := by
    calc
      _ = ∑ i ∈ s, ∑ r : Fin w, if bad r i then (1:ℝ) else 0 := by
        rw [sum_comm (s := s)]
        simp only [c,sum_boole]
      _ ≤ ∑ _i ∈ s, (m:ℝ) := sum_le_sum fun i _ => strip_count m (x i)
      _ = _ := by
        simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
        field_simp
  obtain ⟨r,_,hr⟩ := exists_le_of_sum_le univ_nonempty hb
  refine ⟨r.val,r.isLt,s.filter (fun i => ¬bad r i),filter_subset _ _,?_,?_⟩
  · have ht : c r + ((s.filter fun i => ¬bad r i).card:ℝ) = s.card := by
      unfold c
      exact_mod_cast (card_filter_add_card_filter_not (s := s) (bad r))
    linarith
  · exact fun i hi => not_lt.mp (mem_filter.mp hi).2

def InBox (r : ℕ) (p : Point) := p.1 < r ∧ p.2 < r

def margin (w m : ℕ) (p : Point) := m ≤ p.1 % w ∧ m ≤ p.2 % w

theorem strips (hw : 0 < w) (m : ℕ) (s : Finset ι) (x : ι → Point) :
    ∃ u : Point, InBox w u ∧ ∃ t ⊆ s, (s.card:ℝ) - t.card ≤ 2*((m:ℝ)/w)*s.card ∧
      ∀ i ∈ t, margin w m (x i+u) := by
  obtain ⟨r,hr,t,ht,et,hx⟩ := strip hw m s fun i => (x i).1
  obtain ⟨v,hv,k,hk,ek,hy⟩ := strip hw m t fun i => (x i).2
  refine ⟨(r,v),⟨hr,hv⟩,k,hk.trans ht,?_,fun i hi => ⟨hx i (hk hi),hy i hi⟩⟩
  linarith only [et,ek,mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (card_le_card ht) : (t.card:ℝ) ≤ s.card) (show 0 ≤ (m:ℝ)/w by positivity)]

end FCI.Routing
