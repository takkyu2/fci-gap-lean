module

public import FCI.Bose.Arc.Routes

/-!
# Budgeting a rotation as one third of one simultaneous step
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical.Arc
open Box Fock Flow Cooling Screen Routing
open _root_.FCI.Frame
open Box.Motion (Schedule place coords side Fits gaugeSize Quiet Palette Params)
set_option exponentiation.threshold 4096
variable {L H : ℕ} [NeZero L] [NeZero H] {θ : Twist}
variable {r C l : ℝ} {a d : Site} {u x z : Cell L H} {m b B : ℕ} {f : Schedule L H}

theorem Book.allowance (k : Book a) (w : Bandpass) (hr : 0 < r) (C : ℝ) :
    ∃ m : ℕ, ∀ b : ℕ, m ≤ b →
      4*(k.fee w (gaugeSize C b) (b/2) + attenuation r (b/2/8)) ≤ Routing.fee b / 3 := by
  let E := k.expense w
  have hk : 0 < k.slope w/2 := half_pos (k.slope_pos w)
  have h₁ := Motion.Schedule.decreasing (8*E*(1+66*C)) 1024 hk
  have h₂ := Motion.Schedule.decreasing 8 0 (show 0 < r/16 by positivity)
  obtain ⟨j,hj⟩ := eventually_atTop.mp (h₁.and h₂)
  obtain ⟨m,hm⟩ := exists_nat_ge j
  refine ⟨m+1,fun b hb => ?_⟩
  obtain ⟨h₃,h₄⟩ := hj b (hm.trans (Nat.cast_le.mpr (by omega)))
  have ht : 1 ≤ (b:ℝ)^1024 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ b by omega))
  have hz := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ht (show 0 ≤ E from k.expense_nn w)) (attenuation_pos (k.slope w/2) b).le
  rw [Book.fee,gaugeSize,Routing.fee,show k.expense w = E from rfl,
    show attenuation (k.slope w) (b/2) = attenuation (k.slope w/2) b by
      unfold attenuation; congr 1; ring,
    show attenuation r (b/2/8) = attenuation (r/16) b by unfold attenuation; congr 1; ring]
  rw [pow_zero,mul_one] at h₄
  linarith only [h₃,h₄,hz]

theorem margin (a : Site) {δ : ℝ} (hd : 0 < δ) :
    ∃ m : ℕ, 8 ≤ m ∧ ∀ b : ℕ, m ≤ b →
      π/2 ≤ δ*((b:ℝ)^2/4) ∧ 8+‖Z a‖ ≤ (b:ℝ)^2/4 := by
  obtain ⟨m,hm⟩ := exists_nat_ge (max (2*π/δ) (4*(8+‖Z a‖)))
  refine ⟨m+8,by omega,fun b hb => ?_⟩
  have he := hm.trans ((Nat.cast_le (α:=ℝ)).mpr (show m ≤ b by omega) |>.trans
    (le_self_pow₀ (by exact_mod_cast (show 1 ≤ b by omega)) (by decide : (2:ℕ) ≠ 0)))
  exact ⟨by linarith only [(div_le_iff₀ hd).mp (le_max_left _ _ |>.trans he)],
    by linarith only [le_max_right _ _ |>.trans he]⟩

omit [NeZero L] [NeZero H] in
theorem sides (h : Motion.Fits L H B) (hb : b ≤ B) :
    2*(b:ℝ)^2 < L ∧ 2*(b:ℝ)^2 < H ∧ b ≤ L ∧ b ≤ H := by
  have hp := h.pos
  have hq := h.left
  have ht := h.right
  have hs : b^2 ≤ B^1024 := (Nat.pow_le_pow_left hb 2).trans
    (Nat.pow_le_pow_right hp (by decide))
  have hu := le_self_pow₀ (show 1 ≤ B from hp) (by decide : (1024:ℕ) ≠ 0)
  exact ⟨by exact_mod_cast (show 2*b^2 < L by omega),by exact_mod_cast
    (show 2*b^2 < H by omega),by omega,by omega⟩

end FCI.Bose.Canonical.Arc
