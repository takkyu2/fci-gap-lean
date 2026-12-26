module

public import FCI.QuotientAverage

/-!
# Matching the spatial cone to the time moment of the spectral window
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset Filter Topology Metric Real
namespace FCI.Radius
open Cooling
open Box Screen Fock Flow

variable {L H : ℕ} [NeZero L] [NeZero H] {r V M N R D : ℝ} {x y c : Cell L H}
  {A B K : EndC L H} {S T : Finset (Cell L H)}

omit [NeZero L] [NeZero H]
variable {d : Scale L H r V}

open Filtering
variable {Δ : ℝ} (b : Window Δ)

def exponent (κ r V M : ℝ) := min (r/4) (κ*√((r/4)/(speed V M+1)))

theorem velocity_pos (V : ℝ) (hm : 0 ≤ M) : 0 < speed V M+1 := by unfold speed; positivity

theorem exponent_pos (hr : 0 < r) (V : ℝ) (hm : 0 ≤ M) :
    0 < exponent b.κ r V M := by
  have := velocity_pos V hm
  have := b.pos
  unfold exponent
  positivity

theorem time_or_space (hr : 0 < r) (hm : 0 ≤ M) (hR : 1 ≤ R) (t : ℝ) :
    (speed V M+1)*|t| - (r/2)*R ≤ -exponent b.κ r V M*√R ∨
      exponent b.κ r V M*√R ≤ b.κ*√|t| := by
  rcases le_total ((speed V M+1)*|t|) (r/4*R) with h|h
  · left
    have he : exponent b.κ r V M * √R ≤ r/4 * R := by
      apply mul_le_mul (min_le_left ..) _ (sqrt_nonneg _) (by positivity)
      exact sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩
    linarith only [h,he]
  right
  refine le_trans (mul_le_mul_of_nonneg_right (min_le_right ..) (sqrt_nonneg R)) ?_
  rw [mul_assoc,← sqrt_mul (div_nonneg (by positivity) (velocity_pos V hm).le)]
  refine mul_le_mul_of_nonneg_left (sqrt_le_sqrt ?_) b.pos.le
  rw [div_mul_eq_mul_div,div_le_iff₀ (velocity_pos V hm),mul_comm |t|]
  exact h

theorem Distributed.trade (h : Distributed d M K) (hm : 0 ≤ M)
    (hk : star K = K) (ha : Series d x N A) (hR : 1 ≤ R) (t : ℝ) :
    error (Supported.space (sites (d.region x R)) 0) (orbit K A t) ≤
      N*(V+1)*exp (-exponent b.κ r V M*√R)*exp (b.κ*√|t|) := by
  have hv := d.size
  have hn := ha.nn
  rcases time_or_space (V := V) b d.rate hm hR t with he|he
  · refine (h.orbit_error hm hk ha t R).trans (le_trans ?_ (le_mul_of_one_le_right
      (by positivity) (one_le_exp_iff.mpr (mul_nonneg b.pos.le (sqrt_nonneg _)))))
    exact mul_le_mul (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hn)
      (exp_le_exp.mpr he) (exp_pos _).le (by positivity)
  refine (error_norm _ _).trans ((orbit_norm hk A t).trans (ha.norm.trans ?_))
  rw [mul_assoc (N*(V+1)),← exp_add]
  exact (le_mul_of_one_le_right hn (le_add_of_nonneg_left hv)).trans
    (le_mul_of_one_le_right (by positivity) (one_le_exp_iff.mpr (by linarith only [he])))

end FCI.Radius
