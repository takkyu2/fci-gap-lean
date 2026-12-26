module

public import FCI.Low
public import FCI.Fibres

/-!
# Placing a zero mode at a fixed point

Removing a particle at t forces three initial jets of every subsequent
one-particle row to vanish there. We keep track of ordinary and triple
zeros by the same finite family.
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.Fock

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} {ψ : State ι}

theorem Sector.mode (h : Sector (n+1) ψ) (v : ι → ℂ) : Sector n (mode v ψ) := by
  intro s hs
  by_contra hn
  apply hs
  change observe s (Fock.mode v ψ) = 0
  rw [mode_apply, map_sum]
  refine sum_eq_zero fun i _ => ?_
  rw [map_smul, observe_at, ann_at]
  split
  · exact smul_zero _
  next hi =>
    have hh : ψ (insert i s) = 0 := by
      by_contra hne
      have he := h _ hne
      rw [card_insert_of_notMem hi] at he
      omega
    rw [hh,mul_zero,smul_zero]

theorem Sector.separate (h : Sector (n+1) ψ) (ha : ∀ i, ann i ψ = 0) : ψ = 0 := by
  by_contra hn
  obtain ⟨s,hs⟩ := some_component hn
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < s.card by rw [h s hs]; omega)
  exact hs (killed (ha i) hi)

end FCI.Fock

namespace FCI.Box
open _root_.FCI.Frame Fock Jets
variable {L H n : ℕ} {θ : Twist} {ψ : State (Orb (Cell L H))} {α : Type}
  {t : α → ℂ} {b : α → ℕ}

structure ZeroMode (θ : Twist) (n : ℕ) (ψ : State (Orb (Cell L H))) : Prop where
  sector : Sector n ψ
  low : Low θ ψ
  pair : ∀ z, Jets.pair (row θ) ψ z = 0

def Pinned (θ : Twist) (t : α → ℂ) (b : α → ℕ) (ψ : State (Orb (Cell L H))) :=
  ∀ x k, k < b x → modes L H θ (t x) k ψ = 0

theorem one_separates (h : Low θ ψ) (hn : Sector (n+1) ψ)
    (ha : ∀ w, oneRow θ ψ w = 0) : ψ = 0 := by
  apply hn.separate
  rintro ⟨x,i⟩
  have h0 : ann (x,0) ψ = 0 := by
    have he := ha (Z (loc x))
    rw [oneRow, h.base] at he
    exact (smul_eq_zero.mp he).resolve_left (factor_ne _ _)
  fin_cases i
  · exact h0
  have hh := one_deriv θ ψ (Z (loc x))
  rw [h.next, h.base, h0, smul_zero, smul_zero, add_zero] at hh
  have h' : oneRow θ ψ = fun _ => 0 := funext ha
  rw [h',deriv_const] at hh
  exact (smul_eq_zero.mp hh.symm).resolve_left (factor_ne _ _)

theorem one_exists (h : Low θ ψ) (hn : Sector (n+1) ψ) (hne : ψ ≠ 0)
    {S : Set ℂ} (hd : Dense S) : ∃ w ∈ S, oneRow θ ψ w ≠ 0 := by
  have ho : IsOpen {w | oneRow θ ψ w ≠ 0} :=
    isOpen_ne_fun (one_diff θ ψ).continuous continuous_const
  apply hd.exists_mem_open ho
  by_contra hp
  apply hne (one_separates h hn ?_)
  exact fun w => Classical.byContradiction fun hh => hp ⟨w,hh⟩

theorem ZeroMode.remove (h : ZeroMode θ (n+1) ψ) (z : ℂ) :
    ZeroMode θ n (oneRow θ ψ z) := by
  refine ⟨h.sector.mode _,h.low.mode _,fun w => ?_⟩
  change Hard (modes L H θ w) (oneRow θ ψ z)
  unfold Hard
  have h1 : modes L H θ w 1 (oneRow θ ψ z) =
      -modes L H θ z 0 (modes L H θ w 1 ψ) := mode_mode _ _ _
  have h2 (ξ : State (Orb (Cell L H))) : modes L H θ w 0 (modes L H θ z 0 ξ) =
      -modes L H θ z 0 (modes L H θ w 0 ξ) := mode_mode _ _ _
  have h3 : modes L H θ w 0 (modes L H θ w 1 ψ) = 0 := h.pair w
  rw [h1,map_neg,h2,h3,map_zero,neg_zero,neg_zero]

theorem ZeroMode.collision (h : ZeroMode θ n ψ) (z : ℂ) (i j : ℕ) (hij : i+j < 3) :
    modes L H θ z i (modes L H θ z j ψ) = 0 := by
  have ha : Anti (modes L H θ z) := anti _ _
  have he := congrFun (iter_pair (row_diff θ) ψ 1) z
  have hz : Jets.pair (row θ) ψ = fun _ => 0 := funext h.pair
  rw [hz,iteratedDeriv_one,deriv_const] at he
  have he2 : modes L H θ z 0 (modes L H θ z 2 ψ) = 0 := by
    change (0:State (Orb (Cell L H))) = w₂ (modes L H θ z) ψ 1 0 1 at he
    simpa [w₂,square ha] using he.symm
  have he1 : modes L H θ z 0 (modes L H θ z 1 ψ) = 0 := h.pair z
  rcases (show (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 0) ∨
      (i = 2 ∧ j = 0) ∨ i = j by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|rfl
  · exact he1
  · exact he2
  · rw [ha,he1,neg_zero]
  · rw [ha,he2,neg_zero]
  · exact square ha _ _

theorem Pinned.jet (hp : Pinned θ t b ψ) (z : ℂ) (i : ℕ) :
    Pinned θ t b (modes L H θ z i ψ) := by
  intro x k hk
  have he : modes L H θ (t x) k (modes L H θ z i ψ) =
      -modes L H θ z i (modes L H θ (t x) k ψ) := mode_mode _ _ _
  rw [he,hp x k hk,map_zero,neg_zero]

theorem Pinned.remove (hp : Pinned θ t b ψ) (h : ZeroMode θ n ψ) (z : ℂ) :
    Pinned θ (extend t z) (extend b 3) (oneRow θ ψ z) := by
  rintro (_|x) k hk
  · exact h.collision z k 0 hk
  · exact hp.jet z 0 x k hk

end FCI.Box
