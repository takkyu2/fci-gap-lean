module

public import FCI.Unisolvent

/-!
# Evaluating all but the last variable

The capacity bound guarantees injectivity at each step at filling one
third. The final vector belongs to the single-particle space.
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.Box
open _root_.FCI.Frame Fock Jets

variable {L H N : ℕ} {θ : Twist} {ψ : State (Orb (Cell L H))}

def ground (L H : ℕ) (θ : Twist) (N : ℕ) : Submodule ℂ (State (Orb (Cell L H))) where
  carrier := {ψ | ZeroMode θ N ψ}
  add_mem' := by
    intro ψ φ h k
    refine ⟨?_,h.low.add k.low,?_⟩
    · intro s hs
      by_cases hx : ψ s = 0
      · exact k.sector s (by simpa [hx] using hs)
      · exact h.sector s hx
    · intro z
      have he : Jets.pair (row θ) (ψ+φ) z =
          Jets.pair (row θ) ψ z + Jets.pair (row θ) φ z := by
        simp [Jets.pair,w₂]
      rw [he,h.pair,k.pair,add_zero]
  zero_mem' := by
    exact ⟨fun s hs => (hs rfl).elim, fun _ => map_zero _, fun z => by simp [Jets.pair,w₂]⟩
  smul_mem' := by
    intro a ψ h
    refine ⟨fun s hs => h.sector s (fun he => hs (by simp [he])),?_,?_⟩
    · intro i
      rw [map_smul,h.low i,smul_zero]
    · intro z
      have he : Jets.pair (row θ) (a • ψ) z = a • Jets.pair (row θ) ψ z := by
        simp [Jets.pair,w₂]
      rw [he,h.pair,smul_zero]

variable {α : Type} {t : α → ℂ} {s : Finset α}

def Placed (θ : Twist) (t : α → ℂ) (s : Finset α) (ψ : State (Orb (Cell L H))) :=
  ∀ x ∈ s, ∀ k < 3, modes L H θ (t x) k ψ = 0

theorem Placed.remove [DecidableEq α] (hp : Placed θ t s ψ) (h : ZeroMode θ N ψ)
    (x : α) : Placed θ t (insert x s) (oneRow θ ψ (t x)) := by
  intro y hy k hk
  rcases mem_insert.mp hy with rfl|hy
  · exact h.collision (t y) k 0 hk
  · have he : modes L H θ (t y) k (oneRow θ ψ (t x)) =
        -modes L H θ (t x) 0 (modes L H θ (t y) k ψ) := mode_mode _ _ _
    rw [he,hp y hy k hk,map_zero,neg_zero]

variable [NeZero L] [NeZero H]

theorem Placed.detect {n : ℕ} (h : ZeroMode θ n ψ) (hp : Placed θ t s ψ)
    (ht : Distinct L H t) (hm : L*H = 3*(n+s.card)) (hn : 2 ≤ n)
    {x : α} (hx : x ∉ s) (hne : ψ ≠ 0) : oneRow θ ψ (t x) ≠ 0 := by
  intro hz
  let u : (↥s) → ℂ := fun y => t y.1
  have hu : Distinct L H u := fun _ _ _ _ h' => Subtype.ext (ht h')
  have hf : Fresh L H u (t x) := by
    intro y j he
    have he' : x = y.val := ht (i := 0) (j := j) (by
      change t x + offset L H 0 = u y + offset L H j
      rw [offset_zero, add_zero, he])
    exact hx (he'.symm ▸ y.property)
  let b := extend (fun _ : (↥s) => 3) 1
  have hb (i) : 0 < b i ∧ b i ≤ 3 := by cases i <;> simp [b,extend]
  have ha : Pinned θ (extend u (t x)) b ψ := by
    rintro (_|y) k hk
    · change k < 1 at hk
      have : k = 0 := by omega
      subst k
      exact hz
    · exact hp _ y.property k hk
  have hh := capacity h hn ha (hu.extend hf) hb hne
  simp [b,Fintype.sum_option,extend] at hh
  omega

theorem detectors (hm : L*H = 3*N) (ht : Distinct L H t) (θ : Twist) (s : Finset α)
    (hs : s.card < N) :
    ∃ A : Op (Orb (Cell L H)), ∀ ψ, ZeroMode θ N ψ →
      ZeroMode θ (N-s.card) (A ψ) ∧ Placed θ t s (A ψ) ∧ (ψ ≠ 0 → A ψ ≠ 0) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨LinearMap.id, fun ψ h => ⟨?_,?_,fun hn => hn⟩⟩
    · simpa
    · simp [Placed]
  | @insert x s hx ih =>
    rw [card_insert_of_notMem hx] at hs ⊢
    obtain ⟨A,hA⟩ := ih (by omega)
    refine ⟨(modes L H θ (t x) 0).comp A,fun ψ h => ?_⟩
    obtain ⟨hn,hp,he⟩ := hA ψ h
    have h1 : N-s.card = N-(s.card+1)+1 := by omega
    have hn' := hn
    rw [h1] at hn'
    exact ⟨hn'.remove _,hp.remove hn _,fun hne =>
      Placed.detect hn hp ht (by omega) (by omega) hx (he hne)⟩

end FCI.Box
