module

public import FCI.Physical

/-!
# Number sectors and observations in the physical Fock basis
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.Fock

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def AtLeast (n : ℕ) (ψ : State ι) := ∀ s, ψ s ≠ 0 → n ≤ s.card
def Sector (n : ℕ) (ψ : State ι) := ∀ s, ψ s ≠ 0 → s.card = n

theorem Sector.atLeast {n : ℕ} {ψ : State ι} (h : Sector n ψ) : AtLeast n ψ :=
  fun s hs => (h s hs).ge

theorem AtLeast.mode {n : ℕ} {ψ : State ι} (h : AtLeast (n+1) ψ) (v : ι → ℂ) :
    AtLeast n (mode v ψ) := by
  intro s hs
  by_contra! hl
  apply hs
  have ha (i : ι) : ann i ψ s = 0 := by
    rw [ann_at]
    split
    · rfl
    next hi =>
      have hh : ψ (insert i s) = 0 := by
        by_contra hn
        have h' := h _ hn
        rw [card_insert_of_notMem hi] at h'
        omega
      rw [hh, mul_zero]
  rw [mode_apply]
  change EuclideanSpace.proj s (∑ i, v i • ann i ψ) = 0
  have he (i : ι) : EuclideanSpace.proj s (ann i ψ) = 0 := ha i
  simp only [map_sum, map_smul, he, smul_zero, sum_const_zero]

def observe (s : Finset ι) : State ι →L[ℂ] ℂ := EuclideanSpace.proj s

@[simp] theorem observe_at (s : Finset ι) (ψ : State ι) : observe s ψ = ψ s := rfl

theorem some_component {ψ : State ι} (h : ψ ≠ 0) : ∃ s, ψ s ≠ 0 := by
  by_contra! he
  exact h (PiLp.ext he)

theorem killed {i : ι} {ψ : State ι} (hi : ann i ψ = 0) {s : Finset ι} (hs : i ∈ s) :
    ψ s = 0 := by
  have h : occ i ψ = 0 := by simp [occ,hi]
  have he := congrArg (fun v : State ι => v s) h
  simpa [occ_at,hs] using he

theorem erased {i : ι} {ψ : State ι} {s : Finset ι} (hi : i ∈ s) (hs : ψ s ≠ 0) :
    ann i ψ (s.erase i) ≠ 0 := by
  rw [ann_at, ite_eq_right (notMem_erase _ _), insert_erase hi]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hs

theorem ann_mode (i : ι) (v : ι → ℂ) (ψ : State ι) :
    ann i (mode v ψ) = - mode v (ann i ψ) := by
  simp only [mode_apply, map_sum, map_smul, ann_ann i, smul_neg, sum_neg_distrib]

variable {X : Type*} [Fintype X] [DecidableEq X]

def NoDouble (ψ : State (Orb X)) : Prop :=
  ∀ x, ann (x,1) (ann (x,0) ψ) = 0

theorem noDouble_iff (ψ : State (Orb X)) :
    NoDouble ψ ↔ energy (repulsion X) ψ = 0 := by
  rw [repulsion_energy, sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp [NoDouble]

theorem NoDouble.mode {ψ : State (Orb X)} (h : NoDouble ψ) (v : Orb X → ℂ) :
    NoDouble (mode v ψ) := by
  intro x
  rw [ann_mode, map_neg, ann_mode, h x, map_zero, neg_zero, neg_zero]

theorem NoDouble.excludes {ψ : State (Orb X)} (h : NoDouble ψ)
    {s : Finset (Orb X)} (hs : ψ s ≠ 0) (x : X) (h0 : (x,0) ∈ s) : (x,1) ∉ s := by
  intro h1
  exact erased h0 hs (killed (h x) (mem_erase.mpr ⟨by simp,h1⟩))

omit [Fintype X] [DecidableEq X] in
def pop (s : Finset (Orb X)) (i : Fin 2) := (s.filter (·.2 = i)).card

theorem pop_sum (s : Finset (Orb X)) (i : Fin 2) :
    pop s i = ∑ x : X, if (x,i) ∈ s then 1 else 0 := by
  have e : s = univ.filter (· ∈ s) := by ext; simp
  conv_lhs => rw [pop, e, card_filter, sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  simp [Fin.sum_univ_two]
  fin_cases i <;> simp

omit [Fintype X] [DecidableEq X] in
theorem pop_card (s : Finset (Orb X)) : pop s 0 + pop s 1 = s.card := by
  have h : (s.filter (·.2 = 1)) = s.filter (fun p => ¬p.2 = 0) := by
    ext p
    simp [show (p.2 = 1) ↔ p.2 ≠ 0 by omega]
  rw [pop, pop, h, card_filter_add_card_filter_not]

theorem minimal {ψ : State (Orb X)} (h : ψ ≠ 0) :
    ∃ s, ψ s ≠ 0 ∧ ∀ t, ψ t ≠ 0 → pop s 1 ≤ pop t 1 := by
  obtain ⟨s,hs⟩ := some_component h
  let T := univ.filter (fun t => ψ t ≠ 0)
  obtain ⟨t,ht,hmin⟩ := exists_min_image T (fun t => pop t 1)
    ⟨s,mem_filter.mpr ⟨mem_univ _,hs⟩⟩
  exact ⟨t,(mem_filter.mp ht).2,fun u hu => hmin u (mem_filter.mpr ⟨mem_univ _,hu⟩)⟩

theorem swap_zero {ψ : State (Orb X)} {s : Finset (Orb X)}
    (h : ∀ t, ψ t ≠ 0 → pop s 1 ≤ pop t 1) {x : X} (hx : (x,1) ∈ s) (y : X) :
    ann (y,0) ψ (s.erase (x,1)) = 0 := by
  rw [ann_at]
  split
  · rfl
  · suffices ψ (insert (y,0) (s.erase (x,1))) = 0 by rw [this, mul_zero]
    by_contra hn
    have ht := h _ hn
    have hx' : (x,1) ∈ s.filter (·.2 = 1) := mem_filter.mpr ⟨hx,rfl⟩
    simp only [pop, filter_insert, filter_erase, show (0:Fin 2) ≠ 1 by decide, ite_false] at ht
    exact (not_le_of_gt (card_erase_lt_of_mem hx')) ht

end FCI.Fock
