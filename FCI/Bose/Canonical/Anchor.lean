module

public import FCI.Bose.Canonical.Trace

/-!
# The repeated pair measures the zero spectator difference
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Twist} {x y z : ℂ}
variable {v : Full L H K}
open JetSeries Radial

variable (t : Twist) (v : Full L H K)
open Cert (Index₂ orders u rot jointFact splitFact)
open EvenCert (dim)

def anchor (D : ℕ) := ∑ d ∈ range (D+1), fourMass t v d 0

def samePair (s : ℂ) := slice t v 0 (-2*s)

theorem samePair_diff : Differentiable ℂ (samePair t v) :=
  (slice_diff t v 0).comp (differentiable_id.const_mul (-2))

theorem anchor_mode (d : ℕ) :
    fourMass t v d 0 = weight * Hol.mass 1 (samePair t v) d := by
  have he : relColumn t v d 0 = tay (slice t v 0) d := by
    simpa only [Nat.add_zero] using mixed_column t v d 0
  unfold samePair
  rw [fourMass,relGram_diag,Hol.mass,tay_scale (slice_diff t v 0)]
  simp only [mul_zero,he,Cert.u,splitFact,Nat.factorial_zero,Nat.cast_one,Nat.sub_zero,
    one_mul,pow_zero,div_one,one_pow,norm_smul,norm_pow,norm_neg,Complex.norm_ofNat,
    mul_pow,pow_right_comm (2:ℝ) d 2]
  rw [show (2:ℝ)^2 = 4 by norm_num]
  field_simp

theorem near_density [NeZero L] [NeZero H] (s : ℂ) :
    nearWeight s * dblMean t v s =
      99/100 * weight^2 * gauss (8193/8192) (samePair t v) s := by
  have hs : shape t v (-(s+s)) (s-s) = samePair t v s := by
    rw [samePair,slice,tay,iteratedDeriv_zero,Nat.factorial_zero,Nat.cast_one,inv_one,one_smul,
      show -2*s = -(s+s) by ring,sub_self]
  rw [nearWeight,dblMean_eq,quadMean_relative,hs,gauss,sub_self,
    show -(s+s) = -2*s by ring,bell,bell,bell,bell,norm_zero,zero_pow (by decide : 2 ≠ 0),
    mul_zero,exp_zero,norm_mul,norm_neg,Complex.norm_ofNat]
  rw [show -(8193/8192)*‖s‖^2 = -(1/8192)*‖s‖^2 + -(1/4)*(2*‖s‖)^2 by ring,exp_add]
  ring

theorem anchor_weight {d : ℕ} (hd : d ≤ 17) :
    9/10 * fourMass t v d 0 ≤ 99/100 * weight^2 *
      (π/(8193/8192) * Hol.mass (8193/8192) (samePair t v) d) := by
  have he : (9/10:ℝ) ≤ 99/100 / (8193/8192)^(d+1) := by
    refine le_trans (b := 99/100 / (8193/8192:ℝ)^18) (by norm_num)
      (div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by omega)))
  rw [anchor_mode]
  refine (mul_le_mul_of_nonneg_right he
    (mul_nonneg weight_pos.le (Hol.mass_nn (by norm_num) _ _))).trans_eq ?_
  rw [Hol.mass,Hol.mass,one_pow,pow_succ]
  have := pi_pos
  unfold weight
  field_simp

theorem anchor_lower [NeZero L] [NeZero H] : 9/10 * anchor t v 17 ≤ near t v := by
  have hp : 0 < 99/100 * weight^2 := by have := weight_pos; positivity
  have hi : Integrable (gauss (8193/8192) (samePair t v)) := by
    have hu := (dbl_weight t v near_int (fun s => (near_pos s).le)).div_const
      (99/100 * weight^2)
    simpa only [near_density, mul_div_cancel_left₀ _ hp.ne'] using hu
  simp only [near,near_density,integral_const_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (gauss_lower (samePair_diff t v) (by norm_num) hi (17+1)) hp.le)
  rw [anchor,mul_sum,mul_sum]
  exact sum_le_sum fun d hd => anchor_weight t v (Nat.le_of_lt_succ (mem_range.mp hd))

theorem anchor_nn (D : ℕ) : 0 ≤ anchor t v D := sum_nonneg (fun _ _ => fourMass_nn ..)

end FCI.Bose.Canonical
