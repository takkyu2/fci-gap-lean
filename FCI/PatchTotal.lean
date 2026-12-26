module

public import FCI.PatchRows

/-!
# Summing the edge losses against one Fourier moment, uniformly in both twists
-/

@[expose] public section
noncomputable section
open Real Finset
open scoped Fin.CommRing
namespace FCI.Box.Patch
open _root_.FCI.Frame Cooling Fock Screen Harmonic


variable {L H D : ℕ} [NeZero L] [NeZero H] [NeZero D] {hL : L ≤ D} {hH : H ≤ D}
    {u : Cell L H → Probe D D} {v : Cell L H → Probe L H}

theorem comparison (t s : Twist) (p : HopRate) (i j : Fin 2)
    (hu : ∀ x y c, |u x y c| ≤ 4*‖c‖)
    (hv : ∀ x y c, |v x y c| ≤ 4*‖c‖)
    (he : ∀ x y, u x (embed hL hH y) = v x y) :
    |(∑ x, ∑ y, u x y (hopping D D t (embed hL hH x,i) (y,j))) -
      (∑ x, ∑ y, v x y (hopping L H s (x,i) (y,j)))| ≤ p.C/p.r*(L+(H:ℝ)) := by
  have hr := p.pos
  have ht := hasSum_sum (s := univ) (fun x _ =>
    (row_series t (embed hL hH x) (u x) p i j).sub (row_series s x (v x) p i j))
  rw [sum_sub_distrib] at ht
  rw [← Real.norm_eq_abs]
  refine (ht.norm_le_of_bounded ((p.series i j).finite.hasSum.mul_left ((L+(H:ℝ))/p.r)) ?_).trans ?_
  rotate_left
  · change (L+(H:ℝ))/p.r * mass (20*p.r) (fun z => hop z i j) ≤ _
    refine (mul_le_mul_of_nonneg_left (mass_le_total (20*p.r) i j)
      (show 0 ≤ (L+(H:ℝ))/p.r by positivity)).trans_eq ?_
    unfold HopRate.C
    ring
  · intro z
    rw [Real.norm_eq_abs]
    refine (edge_total t s z (fun a => hop a i j) hu hv he).trans ?_
    simp only [Harmonic.cost,Harmonic.weight]
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have hx : 16*p.r*radius z ≤ exp (20*p.r*radius z) := by
      linarith only [mul_nonneg hr.le (Nat.cast_nonneg (radius z):0 ≤ (radius z:ℝ)),
        Real.add_one_le_exp (20*p.r*radius z)]
    exact le_trans (le_of_eq (by field_simp)) (mul_le_mul_of_nonneg_left hx
      (show 0 ≤ (L+(H:ℝ))/p.r by positivity))

end FCI.Box.Patch
