module

public import FCI.Bose.Pour.Beam

/-!
# Detector evaluation through arbitrary windings of the two-sublattice torus
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Pour
open Fock Box MeasureTheory
open _root_.FCI.Frame
variable {L H n m : ℕ} {θ : Twist} {z w c : ℂ} {r R : ℝ} {ψ : Space L H}
variable {x y : Cell L H} {p : Orb (Cell L H)}

variable [NeZero L] [NeZero H]

def leak (t : Twist) (p : Orb (Cell L H)) := Bose.row (Canonical.upper L H t p)

theorem high_rows (t : Twist) (v : Space L H) :
    Canonical.spinHigh t v = ∑ p, ‖leak t p v‖^2 :=
  projector_count (plane_proj t).compl v

theorem pick_sum (s : Site) (t : Twist) (v : Space L H) :
    ∑ x, ‖leak t (pick x s) v‖^2 ≤ Canonical.spinHigh t v := by
  have hi : Function.Injective (fun x : Cell L H => pick x s) := by
    intro x y h
    exact add_right_cancel (congrArg Prod.fst h)
  rw [high_rows]
  rw [← sum_image (f := fun p => ‖leak t p v‖^2) hi.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

def mag (z : ℂ) := 2 * exp (‖z‖^2/4)

theorem wave_sample (t : Twist) (x : Cell L H) (s : Site) :
    ∃ a : ℂ, ‖a‖ = mag (Z s) ∧
      wave t x (Z s) = a • (Bose.lower (pick x s) - leak t (pick x s)) := by
  obtain ⟨j,hj⟩ := arise x (coarse s)
  let p := pick x s
  let d := multiplier 0 0 (loc x) (Z s)
  have hd : d ≠ 0 := norm_pos_iff.mp (by unfold d; rw [norm_multiplier]; positivity)
  have hp : Bose.tile p + Z (turn (2*L) H j) = Z s + pos (loc x) := by
    rw [Bose.tile,← pos_turn,add_assoc,← pos_add]
    change subsite (slot s) + pos (loc (x + cellOf L H (coarse s)) + _) = _
    rw [hj,add_comm (loc x),pos_add,← add_assoc,reconstruct]
  let a := (Bose.seam t L H j (Bose.tile p) * scalar (loc p.1) p.2)/d
  refine ⟨a,?_,?_⟩
  · rw [show a = _ / d from rfl,norm_div,norm_mul,seam_norm,hp,Canonical.scalar_norm,
      show ‖d‖ = _ from norm_multiplier _ _ _ _,mag]
    rw [div_eq_mul_inv,← exp_neg,mul_left_comm _ (2:ℝ),← mul_assoc,
      mul_assoc (2:ℝ),← exp_add,mul_assoc,← exp_add]
    congr 2
    ring
  · have he (q : Orb (Cell L H)) : beam t x q (Z s) = a * plane L H t p q := by
      have hh := assay_centre t x q (Z s)
      rw [← hp,assay_turn,assay_sample] at hh
      change _ = d * beam t x q (Z s) at hh
      rw [show a = _ / d from rfl,div_mul_eq_mul_div,eq_div_iff hd,mul_comm _ d,
        ← hh,mul_assoc]
    rw [show Bose.lower p - leak t p = Bose.row (plane L H t p) from
        sub_eq_of_eq_add (row_split _ _)]
    simp only [wave,Bose.row,he,smul_sum,mul_smul]

end FCI.Bose.Pour
