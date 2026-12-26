module

public import FCI.Marks

/-!
# Exact dense kernel for the two-orbital untruncated model

This is a statement about zeros, with no uniform lower bound on nonzero
singular values. Superpositions of dense charge sectors are allowed.
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.Box
open _root_.FCI.Frame Fock Jets

variable {L H : ℕ} [NeZero L] [NeZero H]
variable {θ : Twist} {ψ : State (Orb (Cell L H))}

theorem dense_triple {r : ℕ} (hr : L*H < 4*r) (hn : AtLeast (r+3) ψ)
    (h : Low θ ψ) (hd : NoDouble ψ) :
    ∀ z, triple (row θ) ψ z = 0 := by
  intro z
  by_contra hne
  obtain ⟨s,hs⟩ := some_component hne
  have hn' : AtLeast r (triple (row θ) ψ z) := ((hn.mode _).mode _).mode _
  have hd' : NoDouble (triple (row θ) ψ z) := ((hd.mode _).mode _).mode _
  have hz := triple_orders h hd (hd'.excludes hs)
  exact hs (degree_nat (p := 3) (triple_diff (row_diff θ) ψ)
    (by simpa using growth_triple θ ψ) (fun _ => by unfold marks; omega) hz
    (by rw [marks_sum]; have := hn' s hs; have := pop_card s; omega) z)

theorem dense_pair {r : ℕ} (hr : L*H < 4*r) (hn : AtLeast (r+3) ψ)
    (h : Low θ ψ) (hd : NoDouble ψ) :
    ∀ z, Jets.pair (row θ) ψ z = 0 := by
  have ht := dense_triple hr hn h hd
  intro z
  by_contra hne
  have hl : Low θ (Jets.pair (row θ) ψ z) := h.w2 z 0 0 1
  obtain ⟨s,hs,hs1⟩ := hl.almost_all hne
  have hn' : AtLeast (r+1) (Jets.pair (row θ) ψ z) := (hn.mode _).mode _
  have hd' : NoDouble (Jets.pair (row θ) ψ z) := (hd.mode _).mode _
  have hz := pair_orders h hd ht (hd'.excludes hs)
  exact hs (degree_nat (p := 2) (pair_diff (row_diff θ) ψ)
    (by simpa using growth_pair θ ψ) (fun _ => by unfold marks; omega) hz
    (by rw [marks_sum]; have := hn' s hs; have := pop_card s; omega) z)

omit [NeZero L] [NeZero H] in
theorem sample_of_pair (h : ∀ z, Jets.pair (row θ) ψ z = 0) :
    samples (lower L H θ) ψ = 0 := by
  unfold samples
  apply sum_eq_zero
  intro x _
  rw [← sample_norm, h]
  simp

/-- (N4) with the continuous side expressed as vanishing of the entire pair.
No particle below n occurs. The twist and both side lengths are arbitrary. -/
theorem N4 {n : ℕ} (hsize : L*H+12 < 4*n) (hn : AtLeast n ψ) (h : Low θ ψ) :
    samples (lower L H θ) ψ = 0 ↔ ∀ z, Jets.pair (row θ) ψ z = 0 := by
  refine ⟨fun hs => ?_,sample_of_pair⟩
  rw [empty_upper (lower_proj θ) (low_iff.mp h)] at hs
  have hd := (noDouble_iff ψ).mpr ((div_eq_zero_iff.mp hs).resolve_right scale_pos.ne')
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ n by omega)
  exact dense_pair (by omega) hn h hd

theorem third_kernel {N : ℕ} (hm : L*H = 3*N) (hs : 36 < L*H)
    (hn : Sector N ψ) (h : Low θ ψ) :
    energy (repulsion (Cell L H)) ψ = 0 ↔ ∀ z, Jets.pair (row θ) ψ z = 0 := by
  have eq := N4 (by omega) hn.atLeast h
  rwa [empty_upper (lower_proj θ) (low_iff.mp h), div_eq_zero_iff,
    or_iff_left scale_pos.ne'] at eq

end FCI.Box
