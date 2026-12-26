module

public import FCI.HoleCount

/-!
# Zero-mode dimension at every lower filling

The displacement tends to zero through a punctured neighbourhood.
The root of the recursion has no marked points, hence no displacement
dependence. The dimension estimate there is unconditional.
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Module
namespace FCI.Box
open _root_.FCI.Frame Fock

variable {L H : ℕ} [NeZero L] [NeZero H] {α : Type} [Fintype α] {t : α → ℂ} {b : α → ℕ}

theorem pin_count (θ : Twist) (n d : ℕ) (ht : Distinct L H t) (hb : ∀ i, 0 < b i ∧ b i ≤ 3)
    (hs : 3*n + d + ∑ i, b i = L*H) :
    ∀ᶠ u in 𝓝[≠] (0:ℂ),
      finrank ℂ (pinSpace L H θ n (shiftedMarks t u) b) ≤ holeCount n d := by
  induction n generalizing α d with
  | zero => exact Eventually.of_forall fun _ => pin_vacuum L H θ _ _
  | succ n ih =>
    induction d generalizing α with
    | zero =>
      rw [holeCount_zero]
      cases n with
      | zero => exact last_rank θ ht hb (by omega)
      | succ n =>
        obtain ⟨z,hz⟩ := (fresh_dense L H t).nonempty
        have ht' := ht.extend hz
        have hi := ih 0 ht' (extend_bound hb (k := 3) (by decide)) (by rw [extend_sum]; omega)
        filter_upwards [hi] with u hu
        have he := pin_over (n := n+2) θ (by omega) (ht'.translate u)
          (extend_bound hb (k := 1) (by decide)) (by rw [extend_sum]; omega)
        change finrank ℂ (pinSpace L H θ (n+2) (shiftedMarks (extend t z) u) (extend b 1)) = 0 at he
        rw [shiftedMarks_extend,holeCount_zero] at hu
        rw [shiftedMarks_extend] at he
        exact (pin_split L H θ (n+1) (shiftedMarks t u) b (z+u)).trans (by rw [he,add_zero]; exact hu)
    | succ d ihd =>
      obtain ⟨z,hz⟩ := (fresh_dense L H t).nonempty
      have ht' := ht.extend hz
      have hi := ih (d+1) ht' (extend_bound hb (k := 3) (by decide)) (by rw [extend_sum]; omega)
      have hk := ihd ht' (extend_bound hb (k := 1) (by decide)) (by rw [extend_sum]; omega)
      filter_upwards [hi,hk] with u hu hv
      rw [shiftedMarks_extend] at hu hv
      rw [← holeCount_step]
      exact (pin_split L H θ n (shiftedMarks t u) b (z+u)).trans (Nat.add_le_add hu hv)

theorem ground_exclusion (θ : Twist) {n d : ℕ} (hm : 3*n+d = L*H) :
    finrank ℂ (ground L H θ n) ≤ holeCount n d := by
  let t : Empty → ℂ := Empty.elim
  let b : Empty → ℕ := Empty.elim
  have h := pin_count (L := L) (H := H) (t := t) (b := b) θ n d (by intro i; cases i)
    (by intro i; cases i) (by simpa using hm)
  obtain ⟨u,hu⟩ := h.exists
  refine le_trans (Submodule.finrank_mono ?_) hu
  exact fun _ hv => ⟨hv,by intro i; cases i⟩

theorem ground_polynomial (θ : Twist) {n d : ℕ} (hm : 3*n+d = L*H) (hd : 0 < d) :
    finrank ℂ (ground L H θ n) ≤ (L*H)^d := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  exact (ground_exclusion θ hm).trans (by rw [← hm]; exact holeCount_poly n d)

theorem ground_holes (θ : Twist) {N n : ℕ} (hm : L*H = 3*N) (hn : n < N) :
    finrank ℂ (ground L H θ n) ≤ (L*H)^(3*(N-n)) := by
  exact ground_polynomial θ (by omega) (by omega)

end FCI.Box
