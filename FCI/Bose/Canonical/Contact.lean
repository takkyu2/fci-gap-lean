module

public import FCI.Bose.Canonical.Sample
public import FCI.Bose.Canonical.Square

/-!
# Applying the metric square to the two-site bosonic contact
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

def dom (L H : ℕ) := Frame.tile (2*L) H 0

theorem compact_dom (L H : ℕ) : IsCompact (dom L H) := compact_tile ..

def row (L H K : ℕ) (θ : Twist) (x : ℂ) : Act (SiteId L H) K :=
  mode K (probe L H θ x)

def hitAt (L H K : ℕ) (θ : Twist) (x : ℂ) : Act (SiteId L H) K :=
  pair K (probe L H θ x)

def removed (θ : Twist) (v : Full L H K) (x : ℂ) := hitAt L H K θ x v

def contact (θ : Twist) (v : Full L H K) := weight * ∫ x in dom L H, ‖removed θ v x‖^2

def twiceHit (θ : Twist) (v : Full L H K) := weight * ∫ x in dom L H, contact θ (removed θ v x)

def fullOp (θ : Twist) (v : Full L H K) := energy (dom L H) (probe L H θ) v

def pairCost (θ : Twist) (v : Full L H K) := bracket (dom L H) (overlap (basis L H θ) (removed θ v))

def singleCost (θ : Twist) (v : Full L H K) :=
  bracket (dom L H) (exchange (basis L H θ) (probe L H θ) (removed θ v))

@[fun_prop] theorem removed_cont (θ : Twist) (v : Full L H K) :
    Continuous (removed θ v) := continuous_pair (probe_cont L H θ) continuous_const

theorem contact_nn (θ : Twist) (v : Full L H K) : 0 ≤ contact θ v :=
  mul_nonneg weight_pos.le (setIntegral_nonneg (compact_dom ..).measurableSet
    fun _ _ => sq_nonneg _)

theorem twice_nn (θ : Twist) (v : Full L H K) : 0 ≤ twiceHit θ v :=
  mul_nonneg weight_pos.le (setIntegral_nonneg (compact_dom ..).measurableSet
    fun _ _ => contact_nn ..)

theorem double_eq (θ : Twist) (v : Full L H K) :
    bracket (dom L H) (product (probe L H θ) (removed θ v)) = twiceHit θ v := by
  have he (p : ℂ × ℂ) :
      product (probe L H θ) (removed θ v) p =
        ((‖removed θ (removed θ v p.1) p.2‖^2:ℝ):ℂ) := by
    unfold product removed hitAt
    rw [pair_pair _ _ v,inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
    rfl
  rw [bracket,setIntegral_prod _ ((product_cont (probe_cont L H θ)
    (removed_cont θ v)).continuousOn.integrableOn_compact ((compact_dom L H).prod (compact_dom L H)))]
  simp only [he,integral_complex_ofReal,Complex.ofReal_re,twiceHit,contact,integral_const_mul]
  ring

theorem damped_square [NeZero L] [NeZero H] (θ : Twist) (hv : Below n v) (hn : n+1 < K) :
    twiceHit θ v + 58/100 * pairCost θ v + 79/100 * singleCost θ v ≤ ‖fullOp θ v‖^2 := by
  rw [← double_eq]
  exact square_families (compact_dom ..) (window L H θ) (probe_cont ..)
    (removed_cont θ v) (fun x => hv.hit (probe L H θ x)) hn

end FCI.Bose.Canonical
