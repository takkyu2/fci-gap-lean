module

public import FCI.Bose.Period
public import FCI.Bose.Entire

/-!
# An odd entire determinant of degree at most two
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose
open Fock

open _root_.FCI.Frame
variable {L H : ℕ} {x y : ℝ} {z w u : ℂ} {i j : Site} {α β : Fin 2}

theorem periodize_growth (β : Fin 2) (x y : ℝ) : Box.Growth (1/2) (periodize β x y) := by
  apply Box.growth_of_periods (L := 2) (H := 1) (periodize_diff β x y).continuous
  intro w s
  rw [show Z (turn 2 1 s) = pos s by simp [pos,wide,turn],translate_periodize,norm_mul,
    norm_multiplier,← mul_assoc,← exp_add]
  congr 2
  ring

def oddPart (x y : ℝ) (u z : ℂ) :=
  periodize 0 x y (u+z)*periodize 1 x y (u-z) -
  periodize 1 x y (u+z)*periodize 0 x y (u-z)

theorem odd_zero (x y : ℝ) (u : ℂ) (i : Site) : oddPart x y u (pos i/2) = 0 := by
  rw [oddPart,show u+pos i/2 = u-pos i/2+pos i by ring,
    translate_periodize,translate_periodize]
  ring

theorem odd_diff (x y : ℝ) (u : ℂ) : Differentiable ℂ (oddPart x y u) := by
  have h := periodize_diff (0:Fin 2) x y
  have h' := periodize_diff (1:Fin 2) x y
  unfold oddPart
  fun_prop

theorem odd_growth (x y : ℝ) (u : ℂ) : Box.Growth 1 (oddPart x y u) := by
  obtain ⟨C,hC,h⟩ := periodize_growth 0 x y
  obtain ⟨D,hD,h'⟩ := periodize_growth 1 x y
  refine ⟨2*(C*D*exp (‖u‖^2/2)),by positivity,fun z => ?_⟩
  have hq : 1/2/2*‖u+z‖^2+1/2/2*‖u-z‖^2 = ‖u‖^2/2+1/2*‖z‖^2 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.sub_re,
      Complex.add_im,Complex.sub_im]
    ring
  unfold oddPart
  refine (norm_sub_le ..).trans ?_
  rw [norm_mul,norm_mul]
  refine (add_le_add (mul_le_mul (h _) (h' _) (norm_nonneg _) (by positivity))
    (mul_le_mul (h' _) (h _) (norm_nonneg _) (by positivity))).trans_eq ?_
  rw [mul_mul_mul_comm C _ D,mul_mul_mul_comm D _ C,← exp_add,hq,exp_add]
  ring

end FCI.Bose
