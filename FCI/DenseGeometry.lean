module

public import FCI.DenseHost

/-!
# The embedded chart, the perimeter, and how many points survive the rim
-/

@[expose] public section
noncomputable section
open Real Finset
namespace FCI.Box.Dense
open Cooling Fock Screen Patch Motion Routing


set_option exponentiation.threshold 12000

variable {L H D B W J j M b m N n u : ℕ} {τ r l δ z a : ℝ}

theorem sizes (h : Host B W D j τ) :
    B ≤ W ∧ W^1024 ≤ D ∧ B^1025 ≤ W^1024 ∧ W^2 ≤ D ∧ B ≤ D := by
  have hb := h.large
  have hw : B ≤ W := by rw [h.scale]; exact le_self_pow₀ (by omega) (by decide)
  have h₁ := h.fits.left
  have h₂ := le_self_pow₀ (show 1 ≤ W^2 from h.fits.pos) (by decide : (1024:ℕ) ≠ 0)
  have h₃ : W ≤ W^2 := le_self_pow₀ (by omega) (by decide)
  have h₄ := Nat.pow_le_pow_left h₃ 1024
  refine ⟨hw,by omega,?_,by omega,by omega⟩
  rw [h.scale,← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by decide)

theorem dimensions (hf : Motion.Chart L H M B) :
    L ≤ B^1025 ∧ H ≤ B^1025 ∧ B ≤ min L H := by
  have ht := hf.cover.trans (Nat.mul_le_mul_right _ hf.many)
  rw [← pow_succ'] at ht
  have hh := le_min hf.left hf.right
  have hx := le_self_pow₀ (show 1 ≤ B from hf.pos) (by decide : (1024:ℕ) ≠ 0)
  exact ⟨(le_max_left ..).trans ht,(le_max_right ..).trans ht,by omega⟩

theorem embedding (h : Host B W D j τ) (hf : Motion.Chart L H M B) :
    L ≤ D ∧ H ≤ D ∧ (∀ i : Cell L H, InBox (W^1024) (natural i)) ∧
    ∀ s : Finset (Cell L H), s.card ≤ W^1664 := by
  obtain ⟨hl,hh,_⟩ := dimensions hf
  obtain ⟨_,hd,hb,_⟩ := sizes h
  refine ⟨hl.trans (hb.trans hd),hh.trans (hb.trans hd),fun i =>
    ⟨i.1.isLt.trans_le (hl.trans hb),i.2.isLt.trans_le (hh.trans hb)⟩,fun s => ?_⟩
  have hv := hf.volume
  rw [mul_assoc] at hv
  have hk : s.card ≤ L*H := by simpa [Cell] using card_le_univ s
  rw [h.scale,← pow_mul]
  exact le_trans (by omega : s.card ≤ B^2051) (Nat.pow_le_pow_right hf.pos (by decide))

theorem retain [NeZero L] [NeZero H] (hf : Motion.Chart L H M B) {s : Finset (Cell L H)} (hs : B^1664 < s.card) :
    ∃ t ⊆ s, s.card ≤ 2*t.card ∧ ∀ x ∈ t, Mesh.Clear x ((B:ℝ)^2) := by
  have hb := hf.large
  obtain ⟨hl,hh,_⟩ := dimensions hf
  have he : 8*B^1027 ≤ B^1664 := calc
    _ ≤ B*B^1027 := Nat.mul_le_mul_right _ (by omega)
    _ = B^1028 := (pow_succ' ..).symm
    _ ≤ _ := Nat.pow_le_pow_right hf.pos (by decide)
  have hr := (rim_bound L H (B^2)).trans (Nat.mul_le_mul_left _ (Nat.add_le_add hl hh))
  rw [show 2*B^2*(B^1025+B^1025) = 4*B^1027 by rw [← two_mul]; ring] at hr
  refine ⟨s \ rim L H (B^2),sdiff_subset,?_,fun x hx => ?_⟩
  · have hc := le_card_sdiff (t := s) (s := rim L H (B^2))
    omega
  · simpa only [Nat.cast_pow] using off_rim (mem_sdiff.mp hx).2

end FCI.Box.Dense
