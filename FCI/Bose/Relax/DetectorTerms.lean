module

public import FCI.Bose.Relax.ModeTerms

/-!
# A common exponential norm for pair, high-mode and barrier jumps
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Relax
open Canonical Cap Loss Box Cooling
variable {L H : ℕ} [NeZero L] [NeZero H] {t : Twist}
open Screen
variable {x : Cell L H} {P : Envelope} {f : SiteId L H → ℂ}

def basePrice := design.P.M*capacity
def maxPrice := max (basePrice*basePrice) (max basePrice (gate design.a capacity))

theorem price_ge : 0 ≤ maxPrice :=
  le_trans (mul_self_nonneg basePrice) (le_max_left ..)

omit [NeZero L] [NeZero H] in
theorem gate_norm (i : SiteId L H) :
    ‖toObs (mark capacity i (gate design.a))‖ ≤ gate design.a capacity := by
  apply ContinuousLinearMap.opNorm_le_bound _ (gate_nn ..)
  intro v
  apply le_of_sq_le_sq _ (mul_nonneg (gate_nn ..) (norm_nonneg _))
  change ‖mark capacity i (gate design.a) v‖^2 ≤ _
  rw [marked_sq,mul_pow,PiLp.norm_sq_eq_of_L2,mul_sum]
  exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (gate_nn ..)
    (gate_mono _ (Nat.le_of_lt_succ (s i).isLt)) _) (sq_nonneg _)

def barrier_terms (i : SiteId L H) : RadialTerms i.1 design.P.r 0 (gate design.a capacity)
    (toObs (mark capacity i (gate design.a))) := by
  have he : Supported (sites (inside i.1 0)) 0 (toObs (mark capacity i (gate design.a))) :=
    mark_body _ (mem_product.mpr ⟨inside_center le_rfl _,mem_univ _⟩) _
  simpa only [mul_zero,exp_zero,mul_one] using!
    RadialTerms.single i.1 design.P.r le_rfl he (gate_norm i)

def lost (z : design.Index L H t) : ℤ :=
  Sum.elim (Sum.elim (fun _ => 2) (fun _ => 1)) (fun _ => 0) z

def detector_terms (z : design.Index L H t) :
    RadialTerms ((design.net L H t).center z) design.P.r (lost z) maxPrice
      (toObs (unscaled z)) := by
  have h := design.fit L H t
  rcases z with (z|i)|i
  · exact (pair_terms (h.two z.1 _ (((design.net L H t).rule z.1).inside z.2))).mono
      (le_max_left ..)
  · exact (mode_terms (h.one i)).mono ((le_max_left ..).trans (le_max_right ..))
  exact (barrier_terms i).mono ((le_max_right ..).trans (le_max_right ..))

end FCI.Bose.Relax
