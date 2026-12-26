module

public import FCI.JetWinding

/-!
# A uniform coherent-kernel remainder with two free endpoints
-/

@[expose] public section
noncomputable section
open Real Filter Topology Finset
namespace FCI.Box
open _root_.FCI.Frame JetSeries

variable {L H m : ℕ} [NeZero L] [NeZero H]

theorem winding_size (hl : m ≤ L) (hh : m ≤ H) {j : Site} (hj : j ≠ 0) :
    (m:ℝ) ≤ ‖periods L H j‖ := by
  rw [periods_pos]
  by_contra! he
  have hz := cellOf_small (cellOf_turn j)
    (he.trans_le (Nat.cast_le.mpr hl)) (he.trans_le (Nat.cast_le.mpr hh))
  exact hj (turn_inj L H (hz.trans (by ext <;> simp [turn])))

theorem rho_wind (L H : ℕ) [NeZero L] [NeZero H] :
    (∑' j, (rho ∘ turn L H) j) ≤ ∑' j, rho j := by
  apply (rho_sum.comp_injective (turn_inj L H)).tsum_le_of_sum_le
  intro s
  simpa only [sum_image (turn_inj L H).injOn,Function.comp_apply,rho] using
    rho_sum.sum_le_tsum (s.image (turn L H)) (fun _ _ => (exp_pos _).le)

def windingError (m n k : ℕ) :=
  (k.factorial:ℝ) * JetSeries.price 1 n * exp (-(m:ℝ)^2/10) * ∑' j, rho j

theorem windingError_nn (m n k : ℕ) : 0 ≤ windingError m n k := by
  have hh : 0 ≤ ∑' j, rho j := tsum_nonneg fun j => (exp_pos _).le
  unfold windingError JetSeries.price
  positivity

theorem windingError_zero (n k : ℕ) :
    Tendsto (fun m => windingError m n k) atTop (𝓝 0) := by
  have he := tendsto_exp_atBot.comp (((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop).const_mul_atTop_of_neg (show (-1/10:ℝ) < 0 by norm_num))
  simpa [windingError,Function.comp_def,div_eq_mul_inv,mul_comm (10:ℝ)⁻¹,neg_mul] using
    ((he.const_mul ((k.factorial:ℝ) * JetSeries.price 1 n)).mul_const (∑' j, rho j))

theorem overlap_error (hl : m ≤ L) (hh : m ≤ H) (t : Twist) (x y : ℂ) (n k : ℕ) :
    ‖overlapJet L H t x y n k - carrier x y * imageCoeff (y-x) n k‖ ≤
      windingError m n k * exp (‖y-x‖^2/4) := by
  let b := (k.factorial:ℝ) * JetSeries.price 1 n * exp (-(m:ℝ)^2/10) * exp (‖y-x‖^2/4)
  have hb : 0 ≤ b := by unfold b JetSeries.price; positivity
  have hs := (overlap_series L H t x y n k).sub (hasSum_ite_eq (0:Site)
    (carrier x y * imageCoeff (y-x) n k))
  refine le_trans (hs.norm_le_of_bounded
    ((rho_sum.comp_injective (turn_inj L H)).hasSum.mul_left b) ?_) ?_
  · intro j
    simp only [Function.comp_apply]
    by_cases hj : j = 0
    · simp only [hj,weight_origin,separation,map_zero,add_zero,ite_true,sub_self,norm_zero]
      exact mul_nonneg hb (exp_pos _).le
    rw [ite_eq_right hj,sub_zero]
    refine (bound_image (r := separation L H x y j) (weight_norm L H t x y j) n k).trans ?_
    have hp := winding_size hl hh hj
    have ht := norm_sub_le (separation L H x y j) (y-x)
    rw [show separation L H x y j-(y-x) = periods L H j by unfold separation; abel] at ht
    simp only [b,rho,← periods_pos,mul_assoc,← exp_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    rw [exp_le_exp]
    nlinarith only [sq_nonneg (‖separation L H x y j‖-‖y-x‖),
      pow_le_pow_left₀ (norm_nonneg _) ht 2,pow_le_pow_left₀ (Nat.cast_nonneg _) hp 2,
      sq_nonneg ‖periods L H j‖]
  · exact (mul_le_mul_of_nonneg_left (rho_wind L H) hb).trans_eq
      (by unfold b windingError; ring)

end FCI.Box
