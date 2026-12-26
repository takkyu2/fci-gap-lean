module

public import FCI.Bose.Canonical.NetDrift
public import FCI.Bose.Canonical.NoDouble

/-!
# Projected double occupancy costs at most a fixed multiple of the contact
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Cap
open Box MeasureTheory _root_.FCI.Frame Canonical
variable {L H K n m : ℕ} {t s : Twist} {v w : Full L H K}

def pairCount (Q : Fock.Hopping (Cell L H)) (v : Full L H K) :=
  ∑ i, ‖mode K (Q i) (mode K (Q i) v)‖^2

theorem pairCount_nn (Q : Fock.Hopping (Cell L H)) (v : Full L H K) : 0 ≤ pairCount Q v :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem at_sample (t : Twist) (v : Full L H K) (p : SiteId L H) :
    ‖mode K (plane L H t p) (mode K (plane L H t p) v)‖^2 ≤ 2*mass t v (Bose.tile p) := by
  have he : Canonical.probe L H t (Bose.tile p) = sampleFactor p • plane L H t p := by
    funext i
    rw [Pi.smul_apply,smul_eq_mul,Canonical.probe,assay_sample,sampleFactor]
    ring
  unfold mass removed hitAt pair
  rw [he,mode_scale,LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.smul_apply,
    LinearMap.smul_apply,map_smul,norm_smul,norm_smul,norm_smul,Complex.norm_real,
    Real.norm_eq_abs,mul_pow,mul_pow,mul_pow,sq_abs,coeff_sq,← mul_assoc,
    show (2:ℝ)*(1/2) = 1 by norm_num,one_mul]
  have hh := factor_lower p
  exact le_trans (le_mul_of_one_le_left (sq_nonneg _) hh)
    (le_mul_of_one_le_left (by positivity) hh)

def sampleCost := 18 / (stake*weight)

theorem sample_pos : 0 < sampleCost := div_pos (by norm_num) (mul_pos stake_pos weight_pos)

theorem sample_le [NeZero L] [NeZero H] (t : Twist) (v : Full L H K) :
    pairCount (plane L H t) v ≤ sampleCost * contact t v := by
  have ht := sum_le_sum (s:=univ) fun (i : SiteId L H) _ => peak t v (Bose.tile i)
  have he := mosaic_shift (mass t v) (mass_cont t v) (mass_move t v) 0
  simp only [add_zero] at he
  rw [← mul_sum,← mul_sum,← he] at ht
  have hc : contact t v = weight * ∫ x in dom L H, mass t v x := rfl
  have hi := sum_le_sum (s:=univ) fun i _ => at_sample t v i
  rw [← mul_sum] at hi
  refine hi.trans ?_
  rw [hc,sampleCost,div_mul_eq_mul_div,le_div_iff₀ (mul_pos stake_pos weight_pos)]
  linarith only [mul_le_mul_of_nonneg_right ht weight_pos.le]

end FCI.Bose.Cap
