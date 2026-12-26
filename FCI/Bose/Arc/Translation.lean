module

public import FCI.Bose.Arc.Quadratic
public import FCI.Bose.Net.Winding
public import FCI.MotionAngle

/-!
# Displaced coherent samples and the two physical twists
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

def shift (L H : ℕ) (t : Twist) (u : ℂ) : Mono L H :=
  Matrix.of (Net.shifted t u)

theorem torus_sends (t : Twist) (a : Site) (b : ℝ) :
    Bose.Sends L H t (Motion.angle L H t (b * Z a)) (b * pos a) := by
  intro z j
  let p : Cell L H := 0
  have he : skew (offset (2*L) H j) (b * pos a)/2 = skew (Z (turn L H j)) (b*Z a) := by
    rw [offset,← pos_turn,skew_smul,skew_smul,mul_div_assoc,Net.skew_pos]
  rw [he,← seam_common t p,← seam_common (Motion.angle _ _ _ _) p]
  change _ * Bose.multiplier (momentum t p).1 (momentum t p).2 _ _ =
    Bose.multiplier (momentum _ p).1 (momentum _ p).2 _ _
  rw [Motion.moved_momentum,Bose.multiplier,Bose.multiplier,Motion.phase_move]
  ring

omit [NeZero L] [NeZero H] in
theorem reverse_sends (h : Bose.Sends L H t s u) : Bose.Sends L H s t (-u) := by
  intro z j
  rw [← h,← mul_assoc,← Complex.exp_add,skew,skew,map_neg]
  ring_nf
  simp

omit [NeZero L] [NeZero H] in
theorem shift_samples (t : Twist) (u : ℂ) (j : Index L H) :
    (fun i => shift L H t u i j) = values L H (slideHalf u (Bose.assay t j)) := by
  funext i
  rw [shift,Matrix.of_apply,Net.shifted,values,slideHalf,div_eq_mul_inv]
  ring

theorem read_shift (h : Bose.Sends L H t s u) (z : ℂ) :
    read L H s z ᵥ* shift L H t u = displacer u z • read L H t (z+u) := by
  funext j
  have e := (h.section_slideHalf (assay_sheet t j)).interpolate.1
  rw [← shift_samples] at e
  simpa only [read,vecMul,dotProduct,synth,slideHalf,Pi.smul_apply,smul_eq_mul] using congrFun e z

theorem shift_left (h : Bose.Sends L H t s u) :
    Bose.plane L H s * shift L H t u = shift L H t u := by
  apply Matrix.ext
  intro i j
  have e := (h.section_slideHalf (assay_sheet t j)).interpolate.2
  rw [← shift_samples] at e
  exact congrFun e i

theorem shift_right (t : Twist) (u : ℂ) :
    shift L H t u * Bose.plane L H t = shift L H t u := by
  apply Matrix.ext
  intro i j
  let f := (scalar (loc i.1) i.2)⁻¹ * displacer u (Bose.tile i)
  have e : shift L H t u i = f • read L H t (Bose.tile i+u) := rfl
  change (shift L H t u i ᵥ* Bose.plane L H t) j = shift L H t u i j
  rw [e,smul_vecMul,read_lower]

omit [NeZero L] [NeZero H] in
theorem undo_disp (u z : ℂ) : displacer u z * displacer (-u) (z+u) = 1 := by
  rw [amp_product,add_neg_cancel,halfPhase,displacer,show (conj u * -u).im = 0 by
    rw [mul_neg,mul_comm,Complex.mul_conj,Complex.neg_im,Complex.ofReal_im,neg_zero]]
  simp

theorem shift_inverse (h : Bose.Sends L H t s u) :
    shift L H s (-u) * shift L H t u = Bose.plane L H t := by
  apply Matrix.ext
  intro i j
  change (shift L H s (-u) i ᵥ* shift L H t u) j = _
  have e : shift L H s (-u) i =
      ((scalar (loc i.1) i.2)⁻¹ * displacer (-u) (Bose.tile i)) •
        read L H s (Bose.tile i + -u) := rfl
  rw [e,smul_vecMul,read_shift h,smul_smul,add_assoc (Bose.tile i) (-u),neg_add_cancel,add_zero,Pi.smul_apply,smul_eq_mul,
    read,assay_sample,mul_assoc ((scalar _ _)⁻¹)]
  have hh := undo_disp (-u) (Bose.tile i)
  rw [neg_neg] at hh
  rw [hh,mul_one,inv_mul_cancel_left₀ (scalar_ne _ _)]

omit [NeZero L] [NeZero H] in
theorem shift_zero (t : Twist) : shift L H t 0 = Bose.plane L H t := by
  apply Matrix.ext
  intro i j
  rw [shift,of_apply,Net.shifted,add_zero,assay_sample,show displacer 0 (Bose.tile i) = 1
    by simp [displacer],mul_one,inv_mul_cancel_left₀ (scalar_ne _ _)]

end FCI.Bose.Canonical.Arc
