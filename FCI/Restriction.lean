module

public import FCI.Low

/-!
# A lower-band spectator has a component with at most one particle in orbital 1

Choose a nonzero coefficient minimizing that occupation. Erase one occupied
orbital 1. The corresponding one-row function vanishes at every sample by
minimality. Any second occupied orbital 1 gives a double zero, violating
the degree bound. This argument does not require an exterior-power basis.
-/

@[expose] public section
noncomputable section
open Finset
open scoped ComplexConjugate
namespace FCI.Box
open _root_.FCI.Frame Fock Jets

variable {L H : ℕ} [NeZero L] [NeZero H]
variable {θ : Twist} {ψ : State (Orb (Cell L H))}

theorem degree_nat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ → E} {l : E →L[ℂ] ℂ} {b : Cell L H → ℕ} {p : ℕ}
    (hf : Differentiable ℂ f) (henv : Growth p f)
    (hb : ∀ x, 0 < b x) (hz : Zeros f l b) (hex : p * (L*H) < ∑ x, b x) :
    ∀ z, l (f z) = 0 := by
  intro z
  by_contra hn
  have hd := degree (Nat.cast_nonneg p) hf hn henv hb hz
  exact (not_le_of_gt hex) (by exact_mod_cast hd)

omit [NeZero L] [NeZero H] in
theorem one_zero_order (h : Low θ ψ) {t : Finset (Orb (Cell L H))}
    (ha : ∀ y, ann (y,0) ψ t = 0) {x : Cell L H} (hx : (x,1) ∈ t) :
    Zeros (oneRow θ ψ) (observe t) (fun y => 1 + if y = x then 1 else 0) := by
  intro y j n hn
  have hn' : n = 0 ∨ (n = 1 ∧ y = x) := by dsimp only at hn; split at hn <;> grind
  rcases hn' with rfl | ⟨rfl,rfl⟩
  · rw [iteratedDeriv_zero, oneRow, point, shift_zero, LinearMap.smul_apply, h.base]
    simp [ha]
  · rw [iteratedDeriv_one, one_deriv, point, shift_one, LinearMap.smul_apply,
      LinearMap.add_apply, LinearMap.smul_apply, h.next, h.base]
    simp [ha, ann_at (y,(1:Fin 2)), hx]

theorem one_separate (h : Low θ ψ) {t : Finset (Orb (Cell L H))}
    (ha : ∀ y, ann (y,0) ψ t = 0) {x : Cell L H} (hx : (x,1) ∈ t) :
    ∀ y, ann (y,1) ψ t = 0 := by
  have h0 := degree_nat (p := 1) (one_diff θ ψ) (by simpa using growth_one θ ψ)
    (fun _ => by omega) (one_zero_order h ha hx)
    (by simp [sum_add_distrib,Cell])
  intro y
  have he : (fun z => observe t (oneRow θ ψ z)) = fun _ => 0 := funext h0
  have hd := (observe t).hasFDerivAt.comp_hasDerivAt (Z (loc y))
    ((one_diff θ ψ) _).hasDerivAt
  have eq := hd.deriv
  rw [Function.comp_def, he, deriv_const, one_deriv, h.next, h.base] at eq
  simpa [ha, factor_ne] using eq.symm

theorem Low.le_one (h : Low θ ψ) {s : Finset (Orb (Cell L H))}
    (hs : ψ s ≠ 0) (hm : ∀ t, ψ t ≠ 0 → pop s 1 ≤ pop t 1) : pop s 1 ≤ 1 := by
  rw [pop, card_le_one]
  rintro ⟨x,i⟩ hi ⟨y,j⟩ hj
  obtain ⟨hi,rfl⟩ := mem_filter.mp hi
  obtain ⟨hj,rfl⟩ := mem_filter.mp hj
  by_contra hne
  exact erased hi hs
    (one_separate h (swap_zero hm hi) (mem_erase.mpr ⟨Ne.symm hne,hj⟩) x)

theorem Low.almost_all (h : Low θ ψ) (hn : ψ ≠ 0) :
    ∃ s, ψ s ≠ 0 ∧ pop s 1 ≤ 1 := by
  obtain ⟨s,hs,hm⟩ := minimal hn
  exact ⟨s,hs,h.le_one hs hm⟩

end FCI.Box
