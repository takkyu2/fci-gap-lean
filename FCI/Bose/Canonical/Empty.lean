module

public import FCI.Bose.Canonical.Auxiliary
public import FCI.Integrated

/-!
# Only lower-band states annihilated by every contact can have zero cost
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Twist} {x y z u : ℂ}
variable {v : Full L H K}
open JetSeries Radial

def Vacant (t : Twist) (v : Full L H K) := ∀ i, mode K (upper L H t i) v = 0

theorem countQ_zero : countQ (upper L H θ) v = 0 ↔ Vacant θ v := by
  rw [countQ,sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _]
  simp [Vacant]

theorem contact_zero [NeZero L] [NeZero H] :
    contact θ v = 0 ↔ ∀ z, removed θ v z = 0 := by
  change weight * (∫ x in dom L H, mass θ v x) = 0 ↔ _
  rw [mul_eq_zero,or_iff_right weight_pos.ne',integral_eq_zero_iff_of_nonneg
    (show ∀ x, 0 ≤ mass θ v x from fun _ => sq_nonneg _) (mass_int θ v)]
  constructor
  · intro h z
    have h0 := congrFun (Box.periodic_zero (L:=2*L) (H:=H) (mass_cont θ v) (mass_move θ v) h) z
    simpa [mass] using h0
  · intro h
    exact Eventually.of_forall fun z => by simp [mass,h]

theorem cost_zero [NeZero L] [NeZero H] :
    cost θ v = 0 ↔ Vacant θ v ∧ ∀ z, removed θ v z = 0 := by
  rw [cost,add_eq_zero_iff_of_nonneg (contact_nn ..) (countQ_nn ..),
    contact_zero,countQ_zero,and_comm]

theorem combined_zero [NeZero L] [NeZero H] :
    combined L H K θ v = 0 ↔ cost θ v = 0 := by
  constructor
  · intro h
    rw [← combined_ip,h,ip,inner_zero_right,Complex.zero_re]
  · intro h
    obtain ⟨hq,hb⟩ := cost_zero.mp h
    have hh : fullOp θ v = 0 := by
      change mean (dom L H) (source θ v) = 0
      simp only [mean,source,hb,map_zero,integral_zero,smul_zero]
    rw [combined_apply,hh]
    simp only [number,LinearMap.sum_apply,LinearMap.comp_apply,hq _,map_zero,sum_const_zero,add_zero]

end FCI.Bose.Canonical
