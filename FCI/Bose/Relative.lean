module

public import FCI.Bose.Pins

/-!
# The last two particles at fixed centre of mass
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

variable (θ : Twist) (ψ : Space L H) (a : ℂ)

def atEnds (i j : ℕ) (z : ℂ) := jet L H θ (a+z) i (jet L H θ (a-z) j ψ)

theorem ends_deriv (z : ℂ) :
    HasDerivAt (atEnds θ ψ a 0 0) (atEnds θ ψ a 1 0 z - atEnds θ ψ a 0 1 z) z := by
  have h1 := (probe_deriv L H θ (a+z)).scomp z ((hasDerivAt_id' z).const_add a)
  have h2 := (probe_velocity θ ψ (a-z)).scomp z ((hasDerivAt_id' z).const_sub a)
  have hh := h1.clm_apply h2
  simp only [Function.comp_def,one_smul,neg_smul,map_neg,← sub_eq_add_neg] at hh
  exact hh

theorem ends_diff : Differentiable ℂ (atEnds θ ψ a 0 0) :=
  fun z => (ends_deriv θ ψ a z).differentiableAt

theorem ends_jet (z : ℂ) (k : ℕ) (hk : k < 2)
    (h : ∀ i j, i+j = k → atEnds θ ψ a i j z = 0) :
    iteratedDeriv k (atEnds θ ψ a 0 0) z = 0 := by
  rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
  · rw [iteratedDeriv_zero,h 0 0 rfl]
  rw [iteratedDeriv_one,(ends_deriv θ ψ a z).deriv,h 1 0 rfl,h 0 1 rfl,sub_zero]

theorem shift_ends (z : ℂ) (j : Site) :
    atEnds θ ψ a 0 0 (z+offset (2*L) H j) =
    (seam θ L H j (a+z) * seam θ L H (-j) (a-z)) • atEnds θ ψ a 0 0 z := by
  have he : a-(z+offset (2*L) H j) = a-z+offset (2*L) H (-j) := by rw [offset_neg]; ring
  simp only [atEnds,jet,ite_true,he,← add_assoc]
  simp only [offset,probe_turn,map_smul,mul_smul]
  exact smul_comm _ _ _

theorem growth_ends [NeZero L] [NeZero H] : Growth 1 (atEnds θ ψ a 0 0) := by
  have hpar (x : ℂ) : ‖a+x‖^2 + ‖a-x‖^2 = 2*‖a‖^2+2*‖x‖^2 := by
    simp only [Complex.sq_norm,Complex.normSq_add,Complex.normSq_sub]
    ring
  apply growth_of_periods (L := 2*L) (H := H) (ends_diff θ ψ a).continuous
  intro z j
  change exp (-(1/2 * ‖z+offset (2*L) H j‖^2)) * ‖atEnds θ ψ a 0 0 (z+offset (2*L) H j)‖ = _
  rw [shift_ends,norm_smul,norm_mul,seam_norm,seam_norm,← Real.exp_add,← mul_assoc,← Real.exp_add]
  congr 2
  have he : a-(z+offset (2*L) H j) = a-z+offset (2*L) H (-j) := by rw [offset_neg]; ring
  have hh := hpar (z+offset (2*L) H j)
  rw [he,← add_assoc] at hh
  unfold offset at hh ⊢
  linarith [hpar z]

end FCI.Bose
