module

public import FCI.RouteFront

/-!
# Counting the union of the synchronized subproblems and their final dilation
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.Routing

set_option exponentiation.threshold 4096

variable {ι : Type} {s l : Finset ι} {b d t u : ℕ} {a x : ι → Point}
  {o : Point → Point} {p : List ℕ}

structure Plan (u b : ℕ) (p : List ℕ) : Prop where
  range : ∀ c ∈ p, u ≤ c ∧ c ≤ b
  cost : spend p ≤ debit u b
  route : ∀ {ι : Type} {s : Finset ι} {x : ι → Point}, s.card ≤ b^1664 →
    (∀ i ∈ s, InBox (b^1024) (x i)) → Apart (u^640) s x →
    ∃ l ⊆ s, (s.card:ℝ)-l.card ≤ debit u b*s.card ∧ ∃ y,
      Walk l p x y ∧ (∀ i ∈ l, InBox (span b) (y i)) ∧ Apart (b^40) l y

theorem collect {r : ℝ} {g : Point → Finset ι} (hg : ∀ z, g z ⊆ slice s a z)
    (hr : ∀ z, ((slice s a z).card:ℝ) - (g z).card ≤ r*(slice s a z).card) :
    ∃ l ⊆ s, (s.card:ℝ)-l.card ≤ r*s.card ∧ ∀ z, slice l a z = g z := by
  classical
  let l := s.filter fun i => i ∈ g (a i)
  have hl : l ⊆ s := filter_subset ..
  have he (z : Point) : slice l a z = g z := by
    ext i
    constructor
    · intro hi
      obtain ⟨hi',eq⟩ := mem_filter.mp hi
      have h := (mem_filter.mp hi').2
      rwa [eq] at h
    · intro hi
      obtain ⟨hi',eq⟩ := mem_filter.mp (hg z hi)
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hi',by rwa [eq]⟩,eq⟩
  have count (k : Finset ι) (hk : k ⊆ s) :
      (k.card:ℝ) = ∑ z ∈ s.image a, ((slice k a z).card:ℝ) := by
    rw [← Nat.cast_sum]
    exact congrArg Nat.cast (card_eq_sum_card_fiberwise
      (show Set.MapsTo a ↑k ↑(s.image a) from fun i hi => mem_image_of_mem _ (hk hi)))
  refine ⟨l,hl,?_,he⟩
  conv_lhs => rw [count s (by rfl),count l hl,← sum_sub_distrib]
  conv_rhs => rw [count s (by rfl),mul_sum]
  exact sum_le_sum fun z _ => by rw [he]; exact hr z

theorem cluster_grow {y : ι → Point} (h : Finer b t) (hw : Walk s p x y)
    (hy : ∀ i ∈ s, InBox (span t) (y i)) (hd : Apart (t^40) s y) :
    Walk s (p++List.replicate (span b) b) x (fun i => scale (b^40) (y i)) ∧
    (∀ i ∈ s, InBox (b^110) (scale (b^40) (y i))) ∧
    Apart (b^40) s (fun i => scale (b^40) (y i)) := by
  have ht := h.high
  have hb := h.lt
  have hb' : 0 < b := by omega
  have h₁ : 0 < b^40 := pow_pos hb' _
  have h₂ (i) (hi : i ∈ s) : InBox (b^110) (scale (b^40) (y i)) :=
    ⟨(Nat.mul_lt_mul_of_pos_left (hy i hi).1 h₁).trans_le h.grow,
      (Nat.mul_lt_mul_of_pos_left (hy i hi).2 h₁).trans_le h.grow⟩
  have h₃ : b^110 ≤ span b := by
    have he : b^110 ≤ b^1024 := Nat.pow_le_pow_right hb' (by decide)
    unfold span
    omega
  refine ⟨hw.append (Walk.expand h₁ (hd.relax h.apart) ?_),h₂,?_⟩
  · exact fun i hi => ⟨(h₂ i hi).1.trans_le h₃,(h₂ i hi).2.trans_le h₃⟩
  · intro i hi j hj he
    have ha : Near (b^40*1) (scale (b^40) (y i)) (scale (b^40) (y j)) := by
      rw [mul_one]
      exact he
    exact hd i hi j hj ((ha.scale_back h₁).relax (one_le_pow₀ (by omega)))

theorem Clustered.local_plan (h : Clustered b (u^640) s a o x)
    (ht : Finer b t) (hp : Plan u t p) :
    ∃ l ⊆ s, (s.card:ℝ)-l.card ≤ debit u t*s.card ∧
      ∃ Y : Point → ι → Point, ∀ z, Walk (slice l a z) (p++List.replicate (span b) b) x (Y z) ∧
        (∀ i ∈ slice l a z, InBox (b^110) (Y z i)) ∧ Apart (b^40) (slice l a z) (Y z) := by
  have one (z : Point) :
      ∃ k ⊆ slice s a z, ((slice s a z).card:ℝ) - k.card ≤ debit u t*(slice s a z).card ∧
      ∃ y, Walk k (p++List.replicate (span b) b) x y ∧ (∀ i ∈ k, InBox (b^110) (y i)) ∧
        Apart (b^40) k y := by
    have hs : ∀ i ∈ slice s a z, InBox (b^40) (x i) :=
      fun i hi => h.small i (mem_filter.mp hi).1
    have hc := (slice_card (h.apart z).inj hs).trans ht.card
    obtain ⟨k,hk,he,y,hw,hy,hd⟩ := hp.route hc
      (fun i hi => ⟨(hs i hi).1.trans_le ht.inside,(hs i hi).2.trans_le ht.inside⟩) (h.apart z)
    exact ⟨k,hk,he,_,cluster_grow ht hw hy hd⟩
  choose g hg hr Y hY using one
  obtain ⟨l,hl,he,hs⟩ := collect hg hr
  exact ⟨l,hl,he,Y,fun z => by rw [hs]; exact hY z⟩

end FCI.Routing
