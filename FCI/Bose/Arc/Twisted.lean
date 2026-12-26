module

public import FCI.Bose.Arc.Translation
public import FCI.MotionWinding

/-!
# The physical translation at an exact cell displacement
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical.Arc
open Box MeasureTheory Hol
open _root_.FCI.Frame
open Matrix
variable {L H : ℕ} {t : Twist} {z w : ℂ}
open Fock (Orb Hopping)
variable {s : Twist} {u : ℂ} [NeZero L] [NeZero H]

open Box.Motion (scalarPhase)

omit [NeZero L] [NeZero H] in
theorem displaced_period (i : Fin 2) (a : Site) (x y : ℝ) (z : ℂ) :
    displacer (pos a) z * periodize i x y (z+pos a) =
      Frame.phase x y a * periodize i x y z := by
  rw [translate_periodize,Bose.multiplier,displacer,
    show (-(conj (pos a))*z - ((‖pos a‖^2:ℝ):ℂ)/2)/2 =
      -((conj (pos a)*z+((‖pos a‖^2:ℝ):ℂ)/2)/2) by ring,Complex.exp_neg]
  field_simp

theorem shift_cell (t : Twist) (a : Site) (i : Index L H) :
    shift L H t (pos a) i =
      (scalarPhase L H t a * border t (cellOf L H a) i) •
        Bose.plane L H t (shiftCell (cellOf L H a) i) := by
  obtain ⟨x,i⟩ := i
  funext j
  obtain ⟨y,j⟩ := j
  rw [shift,of_apply,Net.shifted,Pi.smul_apply,smul_eq_mul,shiftCell_at,
    Bose.plane,fold_entry,Bose.assay]
  simp only [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have h := displaced_period j a (freq t.1 k.1) (freq t.2 k.2)
    (Bose.tile (L:=L) (H:=H) (x,i))
  rw [chi_phase] at h
  have hr : chi t k (loc y) * chi t k (-a) * chi t k (-loc x) =
      chi t k (Box.seam x a) * chi t k (-loc (x+cellOf L H a) + loc y) := by
    simp only [← chi_add]
    congr 1
    unfold Box.seam land
    abel
  rw [Motion.phase_border _ _ _ k]
  rw [mul_assoc ((scalar _ _)⁻¹),mul_left_comm (displacer ..),
    mul_left_comm (displacer ..),h]
  simp only [Bose.tile,translate_periodize,Bose.multiplier,chi_phase,fibre,band,
    Matrix.smul_apply,smul_eq_mul,gram_apply,scalar]
  have hw : weightAt i ≠ 0 := div_ne_zero (Complex.exp_ne_zero _) two_ne_zero
  rw [mul_assoc (parity a:ℂ) (chi t k (Box.seam _ _)),mul_assoc (chi _ _ _)]
  have hx : (parity (loc x):ℂ) ≠ 0 := by unfold parity; split <;> norm_num
  have hn := Complex.ofReal_ne_zero.mpr (denominator (freq t.1 k.1) (freq t.2 k.2)).ne'
  field_simp
  linear_combination (scale L H:ℂ)^2 * (parity a:ℂ) *
    periodize j (freq t.1 k.1) (freq t.2 k.2) (subsite i) * hr

end FCI.Bose.Canonical.Arc
