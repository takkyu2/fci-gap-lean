module

public import FCI.Bose.Net.Gauge

/-!
# A common Lipschitz constant before choosing the torus
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Net

open Box Fock
variable {L H n : ℕ} {t s : Twist} {u : ℂ} {v : Space L H}
open _root_.FCI.Frame
variable {p i : Orb (Cell L H)} {C : ℝ}

theorem core_size (t : Twist) (i p : Orb (Cell L H)) (u : ℂ) :
    ‖core t i p u‖ = (1/2 : ℝ) * exp (‖u‖^2/4-‖subsite i.2+u‖^2/4) *
      ‖Pour.beam t i.1 p (subsite i.2+u)‖ := by
  have he : Bose.tile i+u = subsite i.2+u + pos (loc i.1) := add_right_comm _ _ _
  rw [core,he,assay_centre,norm_mul,norm_mul,norm_inv,Canonical.scalar_norm,
    Complex.norm_exp,norm_mul,norm_multiplier,← he]
  rw [mul_inv,← exp_neg,← mul_assoc]
  congr 1
  rw [mul_assoc (2:ℝ)⁻¹,mul_assoc (2:ℝ)⁻¹,← exp_add,← exp_add,one_div]
  congr 2
  simp only [Complex.div_ofNat_re,Complex.neg_im,Complex.neg_re,Complex.mul_re,
    Complex.conj_re,Complex.conj_im,Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im]
  ring

def Control (C : ℝ) : Prop :=
  ∀ {L H : ℕ} [NeZero L] [NeZero H] (t : Twist) (i p : Orb (Cell L H)) (u : ℂ),
    ‖u‖ ≤ 2 → ‖core t i p u‖ ≤ C

theorem control : ∃ C ≥ (0:ℝ), Control C := by
  obtain ⟨r,h⟩ := some_decay
  obtain ⟨C,hC,hc⟩ := Pour.beam_root h 4
  refine ⟨1/2 * exp 1 * C,by positivity,?_⟩
  intro L H _ _ t i p u hu
  have hi : ‖subsite i.2+u‖ ≤ 4 := (norm_add_le ..).trans (by linarith [subsite_norm i.2])
  have hp := (hc t i.1 _ hi p).trans (mul_le_of_le_one_right hC
    (decay_le (half_pos h.pos).le _ _))
  rw [core_size]
  refine mul_le_mul (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num)) hp
    (norm_nonneg _) (by positivity)
  nlinarith [norm_nonneg u,sq_nonneg ‖subsite i.2+u‖]

variable [NeZero L] [NeZero H]

theorem Control.matrix (h : Control C) (hu : ‖u‖ ≤ 1) (i p : Orb (Cell L H)) :
    ‖matrix t u i p‖ ≤ C * (8*((L:ℝ)+H)+6)*‖u‖ := by
  have he := unit_drift (core_diff t i p) (h t i p) hu
  have h₀ := h t i p 0 (by simp)
  let g := radial (Bose.tile i) u
  let f := core t i p
  have hi : ‖g*f u-f 0‖ ≤ C*(8*((L:ℝ)+H)+6)*‖u‖ := by
    rw [show g*f u-f 0 = g*(f u-f 0)+(g-1)*f 0 by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    have h₁ := (mul_le_of_le_one_left (norm_nonneg (f u-f 0))
      (radial_le (Bose.tile i) u)).trans he
    have h₂ := mul_le_mul (radial_drift i hu) h₀ (norm_nonneg _) (by positivity)
    unfold g f at *
    linarith only [h₁,h₂]
  rw [Net.matrix,Matrix.of_apply,shifted_eq,shifted_eq,
    show radial (Bose.tile i) 0 = 1 by simp [radial,skew],one_mul]
  exact hi


end FCI.Bose.Net
