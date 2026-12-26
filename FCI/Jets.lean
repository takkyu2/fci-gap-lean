module

public import FCI.Mode

/-!
# Orders at an individual sample after observing spectators

The indices denote derivatives, with no factorials divided out. The
recursions are the product rules for the two- and three-particle Wronskians.
-/

@[expose] public section
namespace FCI.Jets

variable {E : Type*} [AddCommGroup E] [Module ℂ E]
variable (a : ℕ → E →ₗ[ℂ] E)

/-- Only the annihilation part of CAR is used here. -/
def Anti : Prop := ∀ i j ψ, a i (a j ψ) = -a j (a i ψ)

def Hard (ψ : E) := a 0 (a 1 ψ) = 0

def w₂ (ψ : E) : ℕ → ℕ → ℕ → E
  | 0, i, j => a i (a j ψ)
  | n+1, i, j => w₂ ψ n (i+1) j + w₂ ψ n i (j+1)

def w₃ (ψ : E) : ℕ → ℕ → ℕ → ℕ → E
  | 0, i, j, k => a i (a j (a k ψ))
  | n+1, i, j, k => w₃ ψ n (i+1) j k + w₃ ψ n i (j+1) k + w₃ ψ n i j (k+1)

variable {a} {ψ : E}

theorem restrict_hard (h : Hard a ψ) (ha : Anti a) (i : ℕ) : Hard a (a i ψ) := by
  unfold Hard at *
  rw [ha 1 i, map_neg, ha 0 i, h, map_zero, neg_zero, neg_zero]

theorem square (ha : Anti a) (i : ℕ) (ψ : E) : a i (a i ψ) = 0 := by
  have h : (2:ℂ) • a i (a i ψ) = 0 := by
    rw [two_smul, ← neg_eq_iff_add_eq_zero]
    exact (ha i i ψ).symm
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

theorem pair_indices (ha : Anti a) (h : Hard a ψ) {i j : ℕ} (hn : a i (a j ψ) ≠ 0) :
    i ≠ j ∧ 2 ≤ i+j := by
  have h' : i ≠ j := by rintro rfl; exact hn (square ha _ _)
  refine ⟨h', ?_⟩
  by_contra! hlt
  rcases (show (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) by omega) with
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hn h
  · exact hn (by rw [ha, show a 0 (a 1 ψ) = 0 from h, neg_zero])

theorem triple_indices (ha : Anti a) (h : Hard a ψ) {i j k : ℕ}
    (hn : a i (a j (a k ψ)) ≠ 0) :
    (i ≠ j ∧ 2 ≤ i+j) ∧ (i ≠ k ∧ 2 ≤ i+k) ∧ (j ≠ k ∧ 2 ≤ j+k) := by
  refine ⟨pair_indices ha (restrict_hard h ha k) hn, pair_indices ha h ?_, pair_indices ha h ?_⟩
  · intro hk
    apply hn
    rw [ha i j, hk, map_zero, neg_zero]
  · intro hk
    exact hn (by rw [hk, map_zero])

theorem triple_vanish (ha : Anti a) (h : Hard a ψ) (n i j k : ℕ)
    (hl : i+j+k+n < 5) : w₃ a ψ n i j k = 0 := by
  induction n generalizing i j k with
  | zero =>
    rw [w₃]
    by_contra hn
    have := triple_indices ha h hn
    omega
  | succ n ih =>
    rw [w₃, ih _ _ _ (by omega), ih _ _ _ (by omega), ih _ _ _ (by omega),
      zero_add, zero_add]

theorem occ_pair_vanish (ha : Anti a) (h : Hard a ψ) {s : ℕ} (hs : s < 2)
    (n i j : ℕ) (hl : i+j+n < 5) : a s (w₂ a ψ n i j) = 0 := by
  induction n generalizing i j with
  | zero =>
    rw [w₂]
    by_contra hn
    have := triple_indices ha h hn
    omega
  | succ n ih =>
    rw [w₂, map_add, ih _ _ (by omega), ih _ _ (by omega), zero_add]

theorem occ_triple_vanish (ha : Anti a) (h : Hard a ψ) {s : ℕ} (hs : s < 2)
    (n i j k : ℕ) (hl : i+j+k+n < 9) : a s (w₃ a ψ n i j k) = 0 := by
  induction n generalizing i j k with
  | zero =>
    rw [w₃]
    by_contra hn
    have h1 := triple_indices ha (restrict_hard h ha k) hn
    have h2 := triple_indices ha h (i := s) (j := j) (k := k)
      (by intro he; exact hn (by rw [ha s i, he, map_zero, neg_zero]))
    have h3 := triple_indices ha h (i := i) (j := j) (k := k)
      (by intro he; exact hn (by rw [he, map_zero]))
    omega
  | succ n ih =>
    rw [w₃, map_add, map_add, ih _ _ _ (by omega), ih _ _ _ (by omega), ih _ _ _ (by omega),
      zero_add, zero_add]

/-- The surviving {0,2,3} term. This identity distinguishes order five for
the first orbital from order four for the second one. -/
theorem extra (ha : Anti a) (h : Hard a ψ) :
    a 0 (w₂ a ψ 4 0 1) = w₃ a ψ 2 0 1 2 + w₃ a ψ 2 0 1 2 := by
  have hz : a 0 (a 1 (a 4 ψ)) = 0 := restrict_hard h ha 4
  have h4 : a 0 (a 4 (a 1 ψ)) = 0 := by rw [ha 4 1, map_neg, hz, neg_zero]
  have h3 : a 0 (a 3 (a 2 ψ)) = -a 0 (a 2 (a 3 ψ)) := by rw [ha 3 2, map_neg]
  have h21 : a 2 (a 1 (a 2 ψ)) = 0 := by rw [ha 2 1, square ha, map_zero, neg_zero]
  simp only [w₂, w₃, map_add, Nat.reduceAdd, square ha, map_zero, hz, h4, h3, h21]
  abel

theorem N3 (ha : Anti a) (h : Hard a ψ) :
    (∀ n < 2, w₃ a ψ n 0 1 2 = 0) ∧
    (∀ s < 2, ∀ n < 6, a s (w₃ a ψ n 0 1 2) = 0) ∧
    w₂ a ψ 0 0 1 = 0 ∧
    (∀ s < 2, ∀ n < 4, a s (w₂ a ψ n 0 1) = 0) ∧
    (w₃ a ψ 2 0 1 2 = 0 → ∀ n < 5, a 0 (w₂ a ψ n 0 1) = 0) := by
  refine ⟨fun n hn => triple_vanish ha h _ _ _ _ (by omega),
    fun s hs n hn => occ_triple_vanish ha h hs _ _ _ _ (by omega), h,
    fun s hs n hn => occ_pair_vanish ha h hs _ _ _ (by omega), ?_⟩
  intro h3 n hn
  rcases (show n < 4 ∨ n = 4 by omega) with ht|rfl
  · exact occ_pair_vanish ha h (by decide) _ _ _ (by omega)
  · rw [extra ha h, h3, zero_add]

end FCI.Jets
