module

public import FCI.Pinned

/-!
# Holomorphic motion of two particles in opposite directions
-/

@[expose] public section
noncomputable section
open Real
namespace FCI.Box
open _root_.FCI.Frame Fock Jets
variable {L H : ℕ} (θ : Twist) (ψ : State (Orb (Cell L H))) (a : ℂ)

def opposite (i j : ℕ) (z : ℂ) := modes L H θ (a+z) i (modes L H θ (a-z) j ψ)

theorem opposite_deriv (i j : ℕ) (z : ℂ) :
    HasDerivAt (opposite θ ψ a i j)
      (opposite θ ψ a (i+1) j z - opposite θ ψ a i (j+1) z) z := by
  have h1 := (derivative_mode (row_diff θ (L := L) (H := H)) i (a+z)).scomp z
    ((hasDerivAt_id' z).const_add a)
  have h2 := (single (row_diff θ) j ψ (a-z)).scomp z ((hasDerivAt_id' z).const_sub a)
  have hh := h1.clm_apply h2
  simp only [Function.comp_def, one_smul, neg_smul, map_neg, ← sub_eq_add_neg] at hh
  exact hh

theorem opposite_diff (i j : ℕ) : Differentiable ℂ (opposite θ ψ a i j) :=
  fun z => (opposite_deriv θ ψ a i j z).differentiableAt

theorem opposite_jet (z : ℂ) (k : ℕ) (hk : k < 3)
    (h : ∀ i j, i+j = k → opposite θ ψ a i j z = 0) :
    iteratedDeriv k (opposite θ ψ a 0 0) z = 0 := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl|rfl|rfl
  · rw [iteratedDeriv_zero, h 0 0 rfl]
  · rw [iteratedDeriv_one, (opposite_deriv θ ψ a 0 0 z).deriv,
      h 1 0 rfl, h 0 1 rfl, sub_zero]
  · have he : deriv (opposite θ ψ a 0 0) =
        fun w => opposite θ ψ a 1 0 w - opposite θ ψ a 0 1 w :=
      funext fun w => (opposite_deriv θ ψ a 0 0 w).deriv
    rw [iteratedDeriv_succ,iteratedDeriv_one,he]
    have hd := ((opposite_deriv θ ψ a 1 0 z).sub (opposite_deriv θ ψ a 0 1 z)).deriv
    rw [h 2 0 rfl,h 1 1 rfl,h 0 2 rfl,sub_zero,sub_zero] at hd
    exact hd

theorem shift_opposite (z : ℂ) (j : Site) :
    opposite θ ψ a 0 0 (z+offset L H j) =
    (twistFactor θ L H j (a+z) * twistFactor θ L H (-j) (a-z)) •
    opposite θ ψ a 0 0 z := by
  have he : a-(z+offset L H j) = a-z+offset L H (-j) := by rw [offset_neg]; ring
  rw [opposite,opposite,he, ← add_assoc, offset, offset, shift_zero, shift_zero,
    LinearMap.smul_apply, LinearMap.smul_apply, map_smul, mul_smul]

theorem growth_opposite [NeZero L] [NeZero H] : Growth 2 (opposite θ ψ a 0 0) := by
  have hpar (x : ℂ) : ‖a+x‖^2 + ‖a-x‖^2 = 2*‖a‖^2+2*‖x‖^2 := by
    simp only [Complex.sq_norm, Complex.normSq_add, Complex.normSq_sub]
    ring
  apply growth_of_periods (L := L) (H := H) (opposite_diff θ ψ a 0 0).continuous
  intro z j
  change exp (-(2/2 * ‖z+offset L H j‖^2)) * ‖opposite θ ψ a 0 0 (z+offset L H j)‖ = _
  rw [shift_opposite, norm_smul, norm_mul, twist_norm, twist_norm, ← Real.exp_add,
    ← mul_assoc, ← Real.exp_add]
  congr 2
  have he : a-(z+offset L H j) = a-z+offset L H (-j) := by rw [offset_neg]; ring
  have hh := hpar (z+offset L H j)
  rw [he,← add_assoc] at hh
  unfold offset at hh ⊢
  linarith [hpar z]

end FCI.Box
