module

public import FCI.RouteJoin

/-!
# Packing sparse points while paying a summable cost per point
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.Routing

set_option exponentiation.threshold 4096

variable {ι : Type} {s : Finset ι} {b d t u : ℕ} {a x : ι → Point}
  {o : Point → Point} {p : List ℕ}

theorem Clustered.advance (h : Clustered b (u^640) s a o x)
    (ht : Finer b t) (hp : Plan u t p) :
    ∃ l ⊆ s, (s.card:ℝ)-l.card ≤ debit u t*s.card ∧
      ∃ y, Walk l (p++List.replicate (span b) b) (fun i => o (a i)+x i) y ∧
        (∀ i ∈ l, InBox (span b) (y i)) ∧ Apart (b^40) l y := by
  obtain ⟨l,hl,he,Y,hY⟩ := h.local_plan ht hp
  have hh := ht.high
  have hb := ht.lt
  have hb' : 32768 ≤ b := by omega
  have hy (i) (hi : i ∈ l) := (hY (a i)).2.1 i (own hi a)
  have hB : ∀ c ∈ p++List.replicate (span b) b, c ≤ b := by
    intro c hc
    rcases List.mem_append.mp hc with hc|hc
    · exact (hp.range c hc).2.trans hb.le
    · exact (List.mem_replicate.mp hc).2.le
  have hclear := clearance hb'
  have ho : ∀ i ∈ l, ∀ j ∈ l, Near (b^110+2*b^2) (o (a i)) (o (a j)) → a i = a j :=
    fun i hi j hj hh => h.clear i (hl hi) j (hl hj) (hh.relax (by omega))
  have hw := Walk.parallel (X := fun _ => x) (Y := Y) (fun z => (hY z).1) hB hy ho
  refine ⟨l,hl,he,_,hw,?_,?_⟩
  · intro i hi
    have h₁ := h.origin i (hl hi)
    have h₂ := hy i hi
    have h₃ : b^110 ≤ b^1024 := Nat.pow_le_pow_right (by omega) (by decide)
    simp only [span,InBox,Prod.fst_add,Prod.snd_add] at h₁ h₂ ⊢
    omega
  · intro i hi j hj he'
    dsimp only at he'
    have ha := h.clear i (hl hi) j (hl hj)
      ((he'.anchor (hy i hi) (hy j hj) (le_refl _)).relax (by omega))
    rw [ha] at he'
    exact (hY (a j)).2.2 i (mem_filter.mpr ⟨hi,ha⟩) j (own hj a) he'.cancel

theorem Plan.next (hu : 32768 ≤ u) (hut : u ≤ t) (h : Finer b t) (hp : Plan u t p) :
    Plan u b (stage b p) := by
  have hl := h.lt
  have hb : 32768 ≤ b := by omega
  have he := debit_next (u := u) (by omega : 0 < t) hl
  refine ⟨?_,(stage_cost hb p).trans ((add_le_add_left hp.cost _).trans he),?_⟩
  · intro c hc
    rcases stage_mem hc with rfl|hk
    · omega
    · exact ⟨(hp.range _ hk).1,(hp.range _ hk).2.trans hl.le⟩
  · intro ι s x hs hx hd
    obtain ⟨k,hk,ek,a,o,y,hc,hw⟩ := regroup hb hx hd hs
    obtain ⟨l,hl',el,z,hz,hy,ha⟩ := hc.advance h hp
    refine ⟨l,hl'.trans hk,?_,z,(hw.sub hl').append hz,hy,ha⟩
    have e := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hk) :
      (k.card:ℝ) ≤ s.card) (debit_nonneg (by omega) hut)
    linarith only [e,ek,el,mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) s.card)]

theorem plan (hu : 32768 ≤ u) (hb : u ≤ b) : ∃ p, Plan u b p := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    by_cases h : b ≤ u^16
    · have ht : b^40 ≤ u^640 := (Nat.pow_le_pow_left h 40).trans_eq (by rw [← pow_mul])
      have he := debit_nonneg (by omega) hb
      refine ⟨[],⟨by simp,he,?_⟩⟩
      intro ι s x _ hx hd
      refine ⟨s,by rfl,by rw [sub_self]; exact mul_nonneg he (by positivity),
        x,.nil fun i _ => rfl,?_,hd.relax ht⟩
      intro i hi
      have := hx i hi
      unfold InBox span at *
      omega
    · obtain ⟨t,hut,ht⟩ := finer hu (not_le.mp h)
      obtain ⟨p,hp⟩ := ih t ht.lt hut
      exact ⟨_,Plan.next hu hut ht hp⟩

/-- The same sequence of scales works for all initial configurations of
cardinality at most the 13/8 power of the side length. -/
theorem packing (hu : 32768 ≤ u) (hb : u ≤ b) (hs : s.card ≤ b^1664)
    (hx : ∀ i ∈ s, InBox (b^1024) (x i)) (hd : Apart (u^640) s x) :
    ∃ l ⊆ s, s.card ≤ 2*l.card ∧ ∃ p y, Walk l p x y ∧
      (∀ i ∈ l, InBox (span b) (y i)) ∧ Apart (b^40) l y ∧
      (∀ c ∈ p, u ≤ c ∧ c ≤ b) ∧ spend p ≤ 2/(u:ℝ) := by
  obtain ⟨p,hp⟩ := plan hu hb
  obtain ⟨l,hl,he,y,hw,hy,ha⟩ := hp.route hs hx hd
  have h : debit u b ≤ 2/(u:ℝ) := sub_le_self _ (by positivity)
  refine ⟨l,hl,?_,p,y,hw,hy,ha,hp.range,hp.cost.trans h⟩
  have hu' : (4:ℝ) ≤ u := by exact_mod_cast (show 4 ≤ u by omega)
  have h' : 2/(u:ℝ) ≤ 1/2 := by rw [div_le_iff₀ (by linarith : (0:ℝ) < u)]; linarith
  have e := mul_le_mul_of_nonneg_right (h.trans h') (Nat.cast_nonneg (α := ℝ) s.card)
  exact_mod_cast (show (s.card:ℝ) ≤ 2*l.card by linarith)

end FCI.Routing
