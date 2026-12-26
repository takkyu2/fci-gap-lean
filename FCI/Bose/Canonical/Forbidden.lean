module

public import FCI.Bose.Canonical.PairDeriv
public import FCI.Bose.Canonical.ThreeGram

/-!
# No symmetric relative motion of degree one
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

variable (t : Twist) (v : Full L H K)

theorem dressed_comm (x : ℂ) (a b : ℕ) (w : Full L H K) :
    dressed L H K t x a (dressed L H K t x b w) =
    dressed L H K t x b (dressed L H K t x a w) := mode_mode ..

theorem first_two (x : ℂ) : triJet t v 0 1 x = triJet t v 1 0 x := by
  simp only [triJet,uJet,vJet,tay,pairField_iter,LinearMap.smul_apply,map_smul]
  norm_num [sum_range_succ,map_smul]
  simp only [dressed_comm t x 0 1]
  module

theorem threeMass_absent : threeMass t v 1 = 0 := by
  have h : fThree t v = fun z => triVec t v ((2/3)/2*z) ((-2/3)*z) := by
    funext z
    rw [fThree_eq]
    ring_nf
  have he : threeColumn t v 1 0 = threeColumn t v 1 1 := by
    simp only [threeColumn,Nat.sub_zero,Nat.sub_self,funext (first_two t v)]
  rw [threeMass,Hol.mass,h,triRay_column]
  norm_num [sum_range_succ,he]

end FCI.Bose.Canonical
