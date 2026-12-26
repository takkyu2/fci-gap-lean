module

public import FCI.Bose.Capacity

/-!
# Injectivity of repeated point evaluation at half filling
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose
open Fock

open _root_.FCI.Frame
variable {L H : ℕ} {x y : ℝ} {z w u : ℂ} {i j : Site} {α β : Fin 2}

open Matrix

open Box
variable {N n : ℕ} {θ : Twist} {ψ : Space L H} {p : Orb (Cell L H)}

def ground (L H : ℕ) (θ : Twist) (N : ℕ) : Submodule ℂ (Space L H) where
  carrier := {ψ | Dark θ N ψ}
  add_mem' := by
    intro ψ φ h k
    refine ⟨fun i => ?_,?_,fun z => ?_⟩
    · rw [map_add,h.low,k.low,add_zero]
    · intro s hs
      by_cases hx : ψ s = 0
      · exact k.sector s (by simpa [hx] using hs)
      · exact h.sector s hx
    · rw [diagonalPair,map_add,map_add]
      exact (congrArg₂ (·+·) (h.pair z) (k.pair z)).trans (add_zero _)
  zero_mem' := ⟨fun _ => map_zero _,fun _ hs => (hs rfl).elim,
    fun z => by simp [diagonalPair]⟩
  smul_mem' := by
    intro a ψ h
    refine ⟨fun i => ?_,fun s hs => h.sector s (fun he => hs (by simp [he])),fun z => ?_⟩
    · rw [map_smul,h.low i,smul_zero]
    · rw [diagonalPair,map_smul,map_smul,← diagonalPair,h.pair,smul_zero]

variable {I : Type} {t : I → ℂ} {s : Finset I}

def Placed (θ : Twist) (t : I → ℂ) (s : Finset I) (ψ : State (Orb (Cell L H))) :=
  ∀ x ∈ s, ∀ k < 2, jet L H θ (t x) k ψ = 0

theorem Placed.remove [DecidableEq I] (hp : Placed θ t s ψ) (h : Dark θ N ψ)
    (x : I) : Placed θ t (insert x s) (probe L H θ (t x) ψ) := by
  intro y hy k hk
  rcases mem_insert.mp hy with rfl|hy
  · exact h.collision (t y) k 0 hk
  · change jet L H θ (t y) k (jet L H θ (t x) 0 ψ) = 0
    rw [jet_comm,hp y hy k hk,map_zero]

variable [NeZero L] [NeZero H]

theorem Placed.detect {n : ℕ} (h : Dark θ n ψ) (hp : Placed θ t s ψ)
    (ht : Distinct (2*L) H t) (hm : L*H = 2*(n+s.card)) (hn : 2 ≤ n)
    {x : I} (hx : x ∉ s) (hne : ψ ≠ 0) : probe L H θ (t x) ψ ≠ 0 := by
  intro hz
  let u : (↥s) → ℂ := fun y => t y.1
  have hu : Distinct (2*L) H u := fun _ _ _ _ h' => Subtype.ext (ht h')
  have hf : Fresh (2*L) H u (t x) := by
    intro y j he
    have he' : x = y.val := ht (i := 0) (j := j) (by
      change t x + offset (2*L) H 0 = u y + offset (2*L) H j
      rw [offset_zero, add_zero, he])
    exact hx (he'.symm ▸ y.property)
  let b := extend (fun _ : (↥s) => 2) 1
  have hb (i) : 0 < b i ∧ b i ≤ 2 := by cases i <;> simp [b,extend]
  have ha : Pin θ (extend u (t x)) b ψ := by
    rintro (_|y) k hk
    · change k < 1 at hk
      have : k = 0 := by omega
      subst k
      exact hz
    · exact hp _ y.property k hk
  have hh := capacity h hn ha (hu.extend hf) hb hne
  simp [b,Fintype.sum_option,extend] at hh
  omega

theorem detectors (hm : L*H = 2*N) (ht : Distinct (2*L) H t) (θ : Twist) (s : Finset I)
    (hs : s.card < N) :
    ∃ A : Op (Orb (Cell L H)), ∀ ψ, Dark θ N ψ →
      Dark θ (N-s.card) (A ψ) ∧ Placed θ t s (A ψ) ∧ (ψ ≠ 0 → A ψ ≠ 0) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨LinearMap.id, fun ψ h => ⟨?_,?_,fun hn => hn⟩⟩
    · simpa
    · simp [Placed]
  | @insert x s hx ih =>
    rw [card_insert_of_notMem hx] at hs ⊢
    obtain ⟨A,hA⟩ := ih (by omega)
    refine ⟨(jet L H θ (t x) 0).comp A,fun ψ h => ?_⟩
    obtain ⟨hn,hp,he⟩ := hA ψ h
    have h1 : N-s.card = N-(s.card+1)+1 := by omega
    have hn' := hn
    rw [h1] at hn'
    exact ⟨hn'.remove _,hp.remove hn _,fun hne =>
      Placed.detect hn hp ht (by omega) (by omega) hx (he hne)⟩


end FCI.Bose
