module

public import FCI.Opposite

/-!
# Accounting for every collision in the last two coordinates
-/

@[expose] public section
noncomputable section
namespace FCI.Box
open _root_.FCI.Frame Fock Jets

variable {L H n : ℕ} {θ : Twist} {ψ : State (Orb (Cell L H))} {α : Type}
  {t : α → ℂ} {b : α → ℕ} {a z : ℂ}

theorem killed_translate {k : ℕ} (hk : k < 3)
    (h : ∀ i ≤ k, modes L H θ z i ψ = 0) (j : Site) :
    modes L H θ (z+offset L H j) k ψ = 0 := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl|rfl|rfl
  · rw [offset, shift_zero, LinearMap.smul_apply, h _ le_rfl,smul_zero]
  · rw [offset, shift_one]
    simp [h 1 le_rfl,h 0 (by decide)]
  · rw [offset, shift_two]
    simp [h 2 le_rfl,h 1 (by decide),h 0 (by decide)]

theorem Pinned.translate (hp : Pinned θ t b ψ) (hb : ∀ x, b x ≤ 3)
    {x : α} {k : ℕ} (hk : k < b x) (j : Site) :
    modes L H θ (t x+offset L H j) k ψ = 0 :=
  killed_translate (hk.trans_le (hb x)) (fun i hi => hp x i (hi.trans_lt hk)) j

theorem crossing (h : ZeroMode θ n ψ) (j : Site) (hz : z+z = offset L H j)
    (i k : ℕ) (hi : i+k < 3) :
    opposite θ ψ a i k z = 0 := by
  have he : a+z = a-z+offset L H j := by rw [← hz]; ring
  rw [opposite,he]
  exact killed_translate (by omega) (fun u hu => h.collision (a-z) u k (by omega)) j

theorem encounters (h : ZeroMode θ n ψ) (hp : Pinned θ t b ψ) (hb : ∀ x, b x ≤ 3)
    (a : ℂ) (x : (α ⊕ α) ⊕ Cell 2 2) (j : Site) (k : ℕ) (hk : k < multiplicity b x) :
    iteratedDeriv k (opposite θ ψ a 0 0) (relative L H t a x + offset L H j) = 0 := by
  rcases x with (x|x)|p
  · change k < b x at hk
    apply opposite_jet _ _ _ _ _ (hk.trans_le (hb x))
    intro i l hil
    have he : a+(relative L H t a (.inl (.inl x)) + offset L H j) = t x + offset L H j :=
      by rw [relative]; ring
    rw [opposite,he]
    exact (hp.jet _ _).translate hb (by omega : i < b x) _
  · change k < b x at hk
    apply opposite_jet _ _ _ _ _ (hk.trans_le (hb x))
    intro i l hil
    have he : a-(relative L H t a (.inl (.inr x)) + offset L H j) = t x + offset L H (-j) :=
      by rw [relative, offset_neg]; ring
    rw [opposite,he,hp.translate hb (by omega : l < b x),map_zero]
  · change k < 3 at hk
    apply opposite_jet _ _ _ _ _ hk
    intro i l hil
    exact crossing h _ (half_twice L H p j) i l (by omega)

end FCI.Box
