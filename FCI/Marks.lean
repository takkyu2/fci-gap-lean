module

public import FCI.Restriction

/-!
# Zeros of simultaneous occupation amplitudes at all translates
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.Box
open _root_.FCI.Frame Fock Jets

variable {L H : ℕ} {θ : Twist} {ψ : State (Orb (Cell L H))}
variable {s : Finset (Orb (Cell L H))}

def marks (r u v : ℕ) (s : Finset (Orb (Cell L H))) (x : Cell L H) : ℕ :=
  r + u*(if (x,0) ∈ s then 1 else 0) + v*(if (x,1) ∈ s then 1 else 0)

theorem marks_sum (r u v : ℕ) (s : Finset (Orb (Cell L H))) :
    ∑ x, marks r u v s x = r*(L*H) + u*pop s 0 + v*pop s 1 := by
  simp only [marks, sum_add_distrib, ← mul_sum, sum_const, card_univ, Cell, Fintype.card_prod,
    Fintype.card_fin, smul_eq_mul, ← pop_sum, mul_comm (L*H)]

theorem triple_orders (h : Low θ ψ) (hd : NoDouble ψ)
    (hs : ∀ x, (x,0) ∈ s → (x,1) ∉ s) :
    Zeros (triple (row θ) ψ) (observe s) (marks 2 4 4 s) := by
  intro x j n hn
  rw [iter_triple (row_diff θ), observe_at]
  obtain ⟨h2,h6,_⟩ := N3 (anti _ _) (h.hard hd x j)
  have hl := h.w3 (point x j) n 0 1 2
  by_cases h0 : (x,0) ∈ s
  · have hn' : n < 6 := by simpa [marks,h0,hs x h0] using hn
    exact killed (hl.kill_base (h6 0 (by decide) n hn')) h0
  by_cases h1 : (x,1) ∈ s
  · have hn' : n < 6 := by simpa [marks,h0,h1] using hn
    exact killed (hl.kill_next (h6 0 (by decide) n hn') (h6 1 (by decide) n hn')) h1
  have hn' : n < 2 := by simpa [marks,h0,h1] using hn
  simp only [h2 n hn', PiLp.zero_apply]

theorem pair_orders (h : Low θ ψ) (hd : NoDouble ψ)
    (ht : ∀ z, triple (row θ) ψ z = 0)
    (hs : ∀ x, (x,0) ∈ s → (x,1) ∉ s) :
    Zeros (Jets.pair (row θ) ψ) (observe s) (marks 1 4 3 s) := by
  intro x j n hn
  rw [iter_pair (row_diff θ), observe_at]
  obtain ⟨_,_,h1,h4,h5⟩ := N3 (anti _ _) (h.hard hd x j)
  have hl := h.w2 (point x j) n 0 1
  by_cases h0 : (x,0) ∈ s
  · have hn' : n < 5 := by simpa [marks,h0,hs x h0] using hn
    have hz : w₃ (jets (row θ) (point x j)) ψ 2 0 1 2 = 0 := by
      have he := congrFun (iter_triple (row_diff θ) ψ 2) (point x j)
      have he' : triple (row θ) ψ = fun _ => 0 := funext ht
      rw [he',iteratedDeriv_succ,iteratedDeriv_one] at he
      simpa using he.symm
    exact killed (hl.kill_base (h5 hz n hn')) h0
  by_cases he : (x,1) ∈ s
  · have hn' : n < 4 := by simpa [marks,h0,he] using hn
    exact killed (hl.kill_next (h4 0 (by decide) n hn') (h4 1 (by decide) n hn')) he
  have hn' : n = 0 := by simpa [marks,h0,he] using hn
  subst n
  simp only [h1, PiLp.zero_apply]

end FCI.Box
