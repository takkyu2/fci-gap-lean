module

public import FCI.MotionKit

/-!
# Canonical local rows of quadratic generators, retained before symmetrization
-/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open Fock _root_.FCI.Frame Jets Harmonic

variable {L H : ℕ}

namespace Motion

open Matrix
variable [NeZero L] [NeZero H] (θ : Twist) (u v z : ℂ)

open Radius (Series Distributed)

def strand (A : Hopping (Cell L H)) (x : Cell L H) :=
  ∑ i : Fin 2, ∑ y : Cell L H, ∑ j : Fin 2, A (x,i) (y,j) • bilinear (x,i) (y,j)

omit [NeZero L] [NeZero H] in
theorem strands (A : Hopping (Cell L H)) : ∑ x, strand A x = dOp A := by
  simp only [strand,dOp_sum,Fintype.sum_prod_type]

omit [NeZero L] [NeZero H] in
theorem strand_sub (A B : Hopping (Cell L H)) (x : Cell L H) :
    strand A x - strand B x = strand (A-B) x := by
  simp only [strand,Matrix.sub_apply,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun y _ => sum_congr rfl fun j _ =>
    (sub_smul (A (x,i) (y,j)) (B (x,i) (y,j)) (bilinear (x,i) (y,j))).symm

namespace Kit

variable (p : Kit) {x : Cell L H} {C m : ℝ} (s : ℝ)

def rowFee (C : ℝ) := 4*volumeSum p.rate*C

theorem fee_nn (hc : 0 ≤ C) : 0 ≤ p.rowFee C :=
  mul_nonneg (mul_nonneg (by norm_num) (volumeSum_pos _)) hc

theorem quadratic {A : Hopping (Cell L H)} (hc : 0 ≤ C)
    (h : ∀ y i j, ‖A (x,i) (y,j)‖ ≤ C*decay (p.r/8) x y) :
    Series (fast L H p.positive) x (p.rowFee C) (strand A x) := by
  have h' (y i j) : ‖A (x,i) (y,j)‖ ≤ decay (5*p.rate) x y*C := by
    rw [mul_comm]
    exact (h y i j).trans (mul_le_mul_of_nonneg_left
      (decay_mono (show 5*p.rate ≤ p.r/8 by unfold rate; linarith [p.pos]) _ _) hc)
  unfold strand
  refine Series.mono (M := ∑ _i : Fin 2, ∑ y, ∑ _j : Fin 2, decay p.rate x y * C)
    (Series.sum (fun i _ => Series.sum fun y _ => Series.sum fun j _ =>
      series_pair p.positive y i j (h' y i j))) ?_
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,
    ← mul_sum,← sum_mul,rowFee]
  linarith only [mul_le_mul_of_nonneg_right (decay_sum p.positive x) hc]

theorem velocity_row (h : ∀ i j, Budget p.r C (fun k => omega k v i j))
    (x : Cell L H) :
    Series (fast L H p.positive) x (p.rowFee C) (strand (hop L H θ v) x) := by
  have hc := (h 0 0).nn
  refine p.quadratic hc fun y i j => ?_
  rw [hop_entry,mul_comm]
  exact (entry_decay p.pos.le (h i j) θ x y).trans
    (mul_le_mul_of_nonneg_right (decay_mono (by linarith [p.pos]) _ _) hc)

theorem changed_velocity (h : ∀ i j, Budget p.r C (fun k => omega k v i j))
    (hx : Mesh.Clear x m) :
    Series (fast L H p.positive) x (toll L H s p.r m * (strain v p.r * p.rowFee C))
      (strand (hop L H (angle L H θ (s*v)) v) x - strand (hop L H θ v) x) := by
  rw [strand_sub,show toll L H s p.r m * (strain v p.r * p.rowFee C) =
    p.rowFee (toll L H s p.r m * (strain v p.r * C)) by unfold rowFee; ring]
  refine p.quadratic (mul_nonneg (toll_nn s) (mul_nonneg (strain_nn v p.pos.le)
    (h 0 0).nn)) fun y i j => ?_
  rw [Matrix.sub_apply,hop_entry,hop_entry]
  exact entry_rate θ v s hx p.pos (h i j) y

end Kit

end Motion
end FCI.Box
