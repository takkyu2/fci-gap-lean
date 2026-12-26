module

public import FCI.Bid

/-!
# A dimension bound for distinguishable labels, without commutation
-/

@[expose] public section
noncomputable section
open Finset Module Real
open scoped InnerProductSpace
namespace FCI.Signal
open Cooling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {A B C : Obs E}

variable {I J : Type} [Fintype J] [Nonempty J] {X : I → J → Obs E} {s : Finset I}

theorem cheap_word (h : Symmetric A) (hx : ∀ i ∈ s, ∀ a, Effect (X i a)) (n : ℕ) :
    ∃ f : I → J, ∃ k : Symmetric (A + ∑ i ∈ s, bet (X i) (f i) n), part k ≤ part h := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty,add_zero]
    exact ⟨fun _ => Classical.arbitrary J,h,le_rfl⟩
  | @insert i s hi ih =>
    obtain ⟨f,k,hk⟩ := ih (fun j hj => hx _ (mem_insert_of_mem hj))
    obtain ⟨a,l,hl⟩ := cheap_label k (hx i (mem_insert_self ..)) n
    refine ⟨Function.update f i a,?_⟩
    rw [sum_insert hi,Function.update_self,show
      (∑ j ∈ s, bet (X j) (Function.update f i a j) n) = ∑ j ∈ s, bet (X j) (f j) n from
        sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)],
      add_comm (bet ..),← add_assoc]
    exact ⟨l,hl.trans hk⟩

theorem witness_word (hx : ∀ i ∈ s, ∀ a, Effect (X i a)) (n : ℕ) :
    ∃ f : I → J, ∃ h : Symmetric (∑ i ∈ s, bet (X i) (f i) n),
      part h ≤ finrank ℂ E := by
  have hz : Symmetric (0:Obs E) := by
    intro v w
    change ⟪(0:Obs E) v,w⟫_ℂ = ⟪v,(0:Obs E) w⟫_ℂ
    simp
  have he := cheap_word hz hx n
  simpa only [zero_add,part_zero] using he

def yieldValue (s : Finset I) (X : I → J → Obs E) (n : ℕ) (f : I → J) (v : E) :=
  n/3 * (∑ i ∈ s, Cooling.val (X i (f i)) v) -
    fee n J * (∑ i ∈ s, ∑ j, Cooling.val (X i j) v)

omit [Nonempty J] [FiniteDimensional ℂ E] in
theorem yield_eq (s : Finset I) (X : I → J → Obs E) (n : ℕ) (f : I → J) (v : E) :
    yieldValue s X n f v = Cooling.val (∑ i ∈ s, bet (X i) (f i) n) v := by
  have he : Cooling.val (∑ i ∈ s, bet (X i) (f i) n) v =
    ∑ i ∈ s, Cooling.val (bet (X i) (f i) n) v := by
    simp only [Cooling.val,sum_apply,inner_sum,Complex.re_sum]
  simp only [yieldValue,he,bet_val,mul_sum,sum_sub_distrib]

theorem dimension {r : ℝ} (hx : ∀ i ∈ s, ∀ a, Effect (X i a)) (n : ℕ)
    (hs : ∀ f : I → J, ∃ v : E, ‖v‖ = 1 ∧ r ≤ yieldValue s X n f v) :
    exp r ≤ finrank ℂ E := by
  obtain ⟨f,k,hk⟩ := witness_word hx n
  obtain ⟨v,hv,he⟩ := hs f
  rw [yield_eq] at he
  exact (exp_le_exp.mpr he).trans ((part_lower k hv).trans hk)

end FCI.Signal
