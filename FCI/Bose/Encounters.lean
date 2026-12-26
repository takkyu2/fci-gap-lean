module

public import FCI.Bose.Relative
public import FCI.Fibres

/-!
# Collision multiplicities in relative coordinates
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

variable {I : Type} {t : I → ℂ} {b : I → ℕ} {a : ℂ}

def hits (b : I → ℕ) : (I ⊕ I) ⊕ Cell 2 2 → ℕ
  | .inl (.inl i) => b i
  | .inl (.inr i) => b i
  | .inr _ => 2

theorem hits_sum [Fintype I] (b : I → ℕ) : ∑ x, hits b x = 2 * ∑ x, b x + 8 := by
  simp [Fintype.sum_sum_type,hits,Cell,two_mul]

theorem crossing (h : Dark θ n ψ) (j : Site) (hz : z+z = offset (2*L) H j)
    (i k : ℕ) (hi : i+k < 2) :
    atEnds θ ψ a i k z = 0 := by
  have he : a+z = a-z+offset (2*L) H j := by rw [← hz]; ring
  rw [atEnds,he]
  exact move_zero (by omega) (fun u hu => h.collision (a-z) u k (by omega)) j

theorem encounters (h : Dark θ n ψ) (hp : Pin θ t b ψ) (hb : ∀ x, b x ≤ 2)
    (a : ℂ) (x : (I ⊕ I) ⊕ Cell 2 2) (j : Site) (k : ℕ) (hk : k < hits b x) :
    iteratedDeriv k (atEnds θ ψ a 0 0) (relative (2*L) H t a x + offset (2*L) H j) = 0 := by
  rcases x with (x|x)|p
  · change k < b x at hk
    apply ends_jet _ _ _ _ _ (hk.trans_le (hb x))
    intro i l hil
    have he : a+(relative (2*L) H t a (.inl (.inl x)) + offset (2*L) H j) = t x + offset (2*L) H j :=
      by rw [relative]; ring
    rw [atEnds,he]
    exact (hp.apply_jet _ _).move hb (by omega : i < b x) _
  · change k < b x at hk
    apply ends_jet _ _ _ _ _ (hk.trans_le (hb x))
    intro i l hil
    have he : a-(relative (2*L) H t a (.inl (.inr x)) + offset (2*L) H j) = t x + offset (2*L) H (-j) :=
      by rw [relative, offset_neg]; ring
    rw [atEnds,he,hp.move hb (by omega : l < b x),map_zero]
  · change k < 2 at hk
    apply ends_jet _ _ _ _ _ hk
    intro i l hil
    exact crossing h _ (half_twice (2*L) H p j) i l (by omega)


end FCI.Bose
