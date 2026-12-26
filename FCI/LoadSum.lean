module

public import FCI.LocalLoad

/-!
# Finite sums of independent local suprema

The argument does not require attainment, simultaneous maximizers or
compactness with respect to the radius.
-/

@[expose] public section
noncomputable section
open Finset Real
namespace FCI.Box
open Fock

theorem sum_sup_le {I : Type*} (s : Finset I) {S : I → Set ℝ} {b : ℝ}
    (hne : ∀ i, (S i).Nonempty)
    (h : ∀ f : I → ℝ, (∀ i ∈ s, f i ∈ S i) → (∑ i ∈ s, f i) ≤ b) :
    ∑ i ∈ s, sSup (S i) ≤ b := by
  classical
  induction s using Finset.induction_on generalizing b with
  | empty => simpa using h (fun _ => 0) (by simp)
  | @insert i s hi ih =>
    rw [sum_insert hi,← le_sub_iff_add_le]
    refine csSup_le (hne i) fun r hr => ?_
    rw [le_sub_iff_add_le,add_comm,← le_sub_iff_add_le]
    refine ih fun f hf => ?_
    have ha : ∀ j ∈ insert i s, Function.update f i r j ∈ S j := by
      intro j hj
      rcases mem_insert.mp hj with he|he
      · subst j
        simpa using hr
      rw [Function.update_of_ne (ne_of_mem_of_not_mem he hi)]
      exact hf j he
    have he := h _ ha
    rw [sum_insert hi,Function.update_self,add_comm] at he
    rw [le_sub_iff_add_le]
    refine le_trans (le_of_eq ?_) he
    exact congrArg (· + r) (sum_congr rfl fun j hj => (Function.update_of_ne
      (ne_of_mem_of_not_mem hj hi) _ _).symm)

variable {L H : ℕ} [NeZero L] [NeZero H] {V : Submodule ℂ (Space L H)}
    {x : Cell L H} {ν b : ℝ} {q : ℕ} {v : Space L H}

theorem zero_load (V : Submodule ℂ (Space L H)) (x : Cell L H) (hv : 0 < ν)
    (q : ℕ) (v : Space L H) : 0 ∈ loadSet V x ν q v :=
  ⟨0,UnitTest.zero V x hv q,by simp⟩

theorem loadTotal_bound (hv : 0 < ν)
    (h : ∀ Y : Cell L H → EndC L H, (∀ x, UnitTest V x ν q (Y x)) →
      (∑ x, ‖Y x v‖^2) ≤ b) :
    loadTotal V ν q v ^ 2 ≤ b := by
  have hn (x) : 0 ≤ sSup (loadSet V x ν q v) :=
    le_csSup (loadSet_bdd ..) (zero_load V x hv q v)
  rw [loadTotal,sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [loadAt,sq_sqrt (hn _)]
  refine sum_sup_le univ (fun i => ⟨_,zero_load _ i hv q v⟩) fun f hf => ?_
  have he (x) : ∃ A, UnitTest V x ν q A ∧ ‖A v‖^2 = f x := hf x (mem_univ _)
  choose Y hy hh using he
  simpa only [hh] using h Y hy

end FCI.Box
