module

public import FCI.JetRank

/-!
# Removing one particle or imposing a simple zero
-/

@[expose] public section
noncomputable section
open Finset Module
namespace FCI.Box
open _root_.FCI.Frame Fock Jets

variable {L H n : ℕ} {θ : Twist} {α : Type} {t : α → ℂ} {b : α → ℕ}

theorem pin_vacuum (L H : ℕ) (θ : Twist) (t : α → ℂ) (b : α → ℕ) :
    finrank ℂ (pinSpace L H θ 0 t b) ≤ 1 := by
  have hi : Function.Injective ((observe ∅).toLinearMap.domRestrict (pinSpace L H θ 0 t b)) := by
    refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun v hv => ?_)
    exact Subtype.ext (v.prop.1.sector.vacuum hv)
  simpa using LinearMap.finrank_le_finrank_of_injective hi

theorem pin_split (L H : ℕ) (θ : Twist) (n : ℕ) (t : α → ℂ) (b : α → ℕ) (z : ℂ) :
    finrank ℂ (pinSpace L H θ (n+1) t b) ≤
      finrank ℂ (pinSpace L H θ n (extend t z) (extend b 3)) +
      finrank ℂ (pinSpace L H θ (n+1) (extend t z) (extend b 1)) := by
  let W := pinSpace L H θ (n+1) t b
  let A := (modes L H θ z 0).domRestrict W
  have hi : LinearMap.range A ≤ pinSpace L H θ n (extend t z) (extend b 3) := by
    rintro _ ⟨v,rfl⟩
    exact ⟨v.prop.1.remove z,v.prop.2.remove v.prop.1 z⟩
  have hk : Submodule.map W.subtype (LinearMap.ker A) ≤
      pinSpace L H θ (n+1) (extend t z) (extend b 1) := by
    rintro _ ⟨v,hv,rfl⟩
    refine ⟨v.prop.1,?_⟩
    rintro (_|i) k h
    · change k < 1 at h
      rw [show k = 0 by omega]
      exact hv
    · exact v.prop.2 i k h
  have he := Submodule.finrank_mono hk
  rw [Submodule.finrank_map_subtype_eq] at he
  exact A.finrank_range_add_finrank_ker.symm.le.trans (Nat.add_le_add (Submodule.finrank_mono hi) he)

theorem pin_over [NeZero L] [NeZero H] [Fintype α] (θ : Twist) (hn : 2 ≤ n)
    (ht : Distinct L H t) (hb : ∀ i, 0 < b i ∧ b i ≤ 3)
    (hs : L*H < 3*n + ∑ i, b i) : finrank ℂ (pinSpace L H θ n t b) = 0 := by
  have he : pinSpace L H θ n t b = ⊥ := by
    apply eq_bot_iff.mpr
    intro v hv
    exact show v = 0 from Classical.byContradiction fun h =>
      (not_le.mpr hs) (capacity hv.1 hn hv.2 ht hb h)
  rw [he,finrank_bot]

theorem extend_sum [Fintype α] (b : α → ℕ) (k : ℕ) :
    ∑ i, extend b k i = k + ∑ x, b x := by simp [Fintype.sum_option,extend]

theorem extend_bound (hb : ∀ i, 0 < b i ∧ b i ≤ 3) {k : ℕ} (hk : 0 < k ∧ k ≤ 3) :
    ∀ i, 0 < extend b k i ∧ extend b k i ≤ 3 := by
  rintro (_|i)
  · exact hk
  · exact hb i

end FCI.Box
