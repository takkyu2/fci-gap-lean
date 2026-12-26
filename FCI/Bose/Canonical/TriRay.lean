module

public import FCI.Bose.Canonical.LocalTaylor

/-!
# Pair and spectator coefficients of a homogeneous ray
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

def triRay (X Y z x : ℂ) := tri t v (X/2*z) (Y*z) x

theorem triRay_eq (X Y z x : ℂ) :
    triRay t v X Y z x = singleField L H K t x (Y*z) (pairField t v (X/2*z) x) := by
  rw [triRay,tri,singleField,pairField,viewed,smul_apply,
    LinearMap.coe_toContinuousLinearMap',map_smul,mul_smul,smul_comm]

theorem triRay_cont (X Y : ℂ) : Continuous (Function.uncurry (triRay t v X Y)) := by
  change Continuous (fun p : ℂ × ℂ => triRay t v X Y p.1 p.2)
  simp only [triRay_eq]
  exact ((singleField_cont t).comp (continuous_snd.prodMk (continuous_const.mul continuous_fst))).clm_apply
    ((pairField_cont t v).comp ((continuous_const.mul continuous_fst).prodMk continuous_snd))

theorem triRay_diff (X Y x : ℂ) :
    Differentiable ℂ (fun z => triRay t v X Y z x) := by
  simp only [triRay_eq]
  exact ((singleField_diff t x).comp (differentiable_id.const_mul Y)).clm_apply
    ((pairField_diff t v x).comp (differentiable_id.const_mul (X/2)))

theorem ray_single (Y x : ℂ) (j : ℕ) (w : Full L H K) :
    tay (fun z => singleField L H K t x (Y*z)) j w = Y^j • uJet L H K t x j w := by
  rw [tay_scale (singleField_diff t x),singleField_tay,smul_apply]
  rfl

theorem ray_pair (X x : ℂ) (p : ℕ) :
    tay (fun z => pairField t v (X/2*z) x) p = X^p • vJet t v p x := by
  rw [tay_scale (pairField_diff t v x),vJet,div_pow,div_eq_mul_inv,mul_smul]

theorem triRay_tay (X Y x : ℂ) (T : ℕ) :
    tay (fun z => triRay t v X Y z x) T =
      ∑ p ∈ range (T+1), (X^p*Y^(T-p)) • triJet t v p (T-p) x := by
  simp only [triRay_eq]
  have hf : Differentiable ℂ (fun z => singleField L H K t x (Y*z)) :=
    (singleField_diff t x).comp (differentiable_id.const_mul Y)
  have hg : Differentiable ℂ (fun z => pairField t v (X/2*z) x) :=
    (pairField_diff t v x).comp (differentiable_id.const_mul (X/2))
  rw [tay_apply hf hg,← sum_range_reflect]
  refine sum_congr rfl fun p hp => ?_
  rw [Nat.add_sub_cancel,Nat.sub_sub_self (Nat.le_of_lt_succ (mem_range.mp hp)),
    ray_single,ray_pair,map_smul,smul_comm,mul_smul]
  rfl

def threeColumn (T p : ℕ) := pack L H (triJet t v p (T-p))

theorem triRay_column (X Y : ℂ) (T : ℕ) :
    tay (fun z => triVec t v (X/2*z) (Y*z)) T =
      ∑ p ∈ range (T+1), (X^p*Y^(T-p)) • threeColumn t v T p := by
  change tay (fun z => pack L H (triRay t v X Y z)) T = _
  rw [pack_tay L H (triRay_cont t v X Y) (triRay_diff t v X Y)]
  simp only [triRay_tay]
  rw [pack_fin L H (f := fun p x => (X^p*Y^(T-p)) • triJet t v p (T-p) x)
    (fun p _ => (triJet_cont t v p (T-p)).const_smul (X^p*Y^(T-p)))]
  exact sum_congr rfl fun p _ => pack_smul L H (triJet_cont t v p (T-p)) _

end FCI.Bose.Canonical
