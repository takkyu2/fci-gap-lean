module

public import FCI.BlockWalk

/-!
# Choice of the smaller square and the unoccupied buffer
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.Routing

set_option exponentiation.threshold 2048

variable {u b t : ℕ}

structure Finer (b t : ℕ) : Prop where
  high : 32768 ≤ t
  lt : t < b
  lower : t^15 ≤ b
  upper : b ≤ t^16

theorem finer (hu : 32768 ≤ u) (hb : u^16 < b) : ∃ t, u ≤ t ∧ Finer b t := by
  have hu' : 1 ≤ u := by omega
  have hub : u < b := (le_self_pow₀ hu' (by decide : (16:ℕ) ≠ 0)).trans_lt hb
  have he : ∃ t : ℕ, b ≤ t^16 := ⟨b,le_self_pow₀ (by omega) (by decide)⟩
  let t := Nat.find he
  have ht : b ≤ t^16 := Nat.find_spec he
  have hut : u < t := by
    by_contra! e
    exact hb.not_ge (ht.trans (Nat.pow_le_pow_left e _))
  have hg : (t-1)^16 < b := not_le.mp (Nat.find_min he (show t-1 < t by omega))
  have hl : t^15 < b := by
    calc
      _ ≤ (2*(t-1))^15 := Nat.pow_le_pow_left (by omega) _
      _ = 32768*(t-1)^15 := by rw [mul_pow]; rfl
      _ ≤ (t-1)*(t-1)^15 := Nat.mul_le_mul_right _ (by omega)
      _ = (t-1)^16 := (pow_succ' _ 15).symm
      _ < _ := hg
  exact ⟨t,hut.le,by omega,(le_self_pow₀ (by omega : 1 ≤ t) (by decide)).trans_lt hl,
    hl.le,ht⟩

theorem Finer.apart (h : Finer b t) : 2*b^2 ≤ t^40 := by
  have ht := h.high
  calc
    _ ≤ t^8*(t^16)^2 := Nat.mul_le_mul
      (le_trans (by omega : 2 ≤ t) (le_self_pow₀ (by omega) (by decide))) (Nat.pow_le_pow_left h.upper _)
    _ = _ := by rw [← pow_mul,← pow_add]

theorem Finer.inside (h : Finer b t) : b^40 ≤ t^1024 := by
  calc
    _ ≤ (t^16)^40 := Nat.pow_le_pow_left h.upper _
    _ = t^(16*40) := (pow_mul ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by have := h.high; omega) (by decide)

theorem Finer.card (h : Finer b t) : b^40 * b^40 ≤ t^1664 := by
  rw [← pow_add]
  calc
    _ ≤ (t^16)^(40+40) := Nat.pow_le_pow_left h.upper _
    _ = t^(16*(40+40)) := (pow_mul ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by have := h.high; omega) (by decide)

theorem Finer.extent (h : Finer b t) : span t ≤ b^70 := by
  have ht := h.high
  have hb := h.lt
  calc
    _ ≤ b * t^(15*69) := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by decide))
    _ = b * (t^15)^69 := by rw [pow_mul]
    _ ≤ b*b^69 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.lower _)
    _ = _ := (pow_succ' b 69).symm

theorem Finer.grow (h : Finer b t) : b^40 * span t ≤ b^110 := by
  refine (Nat.mul_le_mul_left _ h.extent).trans_eq ?_
  rw [← pow_add]

theorem clearance (hb : 32768 ≤ b) :
    b^110 + (b^40 + 2*b^2) ≤ b^40*b^80 := by
  have h₁ : b^40 ≤ b^110 := Nat.pow_le_pow_right (by omega) (by decide)
  have h₂ : b^2 ≤ b^110 := Nat.pow_le_pow_right (by omega) (by decide)
  have h₃ : 4*b^110 ≤ b^40*b^80 := by
    calc
      _ ≤ b*b^110 := Nat.mul_le_mul_right _ (by omega)
      _ = b^111 := (pow_succ' _ _).symm
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by decide)
  omega

theorem guard_lt (hb : 32768 ≤ b) : 2*b^2 < b^3 := by
  rw [pow_succ' _ 2]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (by omega) _)

theorem Near.scale_back {u v : Point} {d : ℕ} (hb : 0 < b)
    (h : Near (b*d) (scale b u) (scale b v)) : Near d u v := by
  have hh {x y : ℕ} (he : b*x ≤ b*y+b*d) : x ≤ y+d := by
    rw [← Nat.mul_add] at he
    exact Nat.le_of_mul_le_mul_left he hb
  exact ⟨⟨hh h.1.1,hh h.1.2⟩,⟨hh h.2.1,hh h.2.2⟩⟩

theorem Near.zero {u v : Point} (h : Near 0 u v) : u = v := by
  simp only [Near,Close] at h
  ext <;> omega

theorem Near.equal_after_scale {u v : Point} {d : ℕ} (hd : d < b)
    (h : Near d (scale b u) (scale b v)) : u = v := by
  have one {x y : ℕ} (e : b*x ≤ b*y+d) : x ≤ y := by
    by_contra! he
    have h₁ := Nat.mul_le_mul_left b (show y+1 ≤ x from he)
    rw [Nat.mul_add,Nat.mul_one] at h₁
    omega
  exact Prod.ext (le_antisymm (one h.1.1) (one h.1.2)) (le_antisymm (one h.2.1) (one h.2.2))

end FCI.Routing
