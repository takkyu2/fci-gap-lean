module

public import FCI.Bose.Canonical.TriRay
public import FCI.RawContact

/-!
# The raw derivative of a symmetric double annihilator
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

theorem single_iter (x : ℂ) (n : ℕ) (w : Full L H K) :
    iteratedDeriv n (singleField L H K t x) 0 w = dressed L H K t x n w := by
  have h := DFunLike.congr_fun (singleField_tay t (L := L) (H := H) (K := K) x n) w
  simp only [tay,smul_apply,LinearMap.coe_toContinuousLinearMap',uJet,LinearMap.smul_apply] at h
  exact (smul_right_injective _ (inv_ne_zero (fac_ne n))) h

theorem single_value_iter (x : ℂ) (n : ℕ) :
    iteratedDeriv n (fun z => singleField L H K t x z v) 0 = dressed L H K t x n v := by
  have h := Hol.iter (ContinuousLinearMap.apply ℂ (Full L H K) v)
    (singleField_diff t (L := L) (H := H) (K := K) x) n 0
  exact h.trans (single_iter t x n v)

theorem pairField_eq (x z : ℂ) : pairField t v z x =
    (coeff:ℂ) • singleField L H K t x z (singleField L H K t x z v) := by
  simp only [pairField,viewed,singleField,smul_apply,LinearMap.coe_toContinuousLinearMap',
    bx_eq,map_smul,← mul_smul,sq]
  congr 1
  ring

theorem pairField_iter (x : ℂ) (p : ℕ) :
    iteratedDeriv p (fun z => pairField t v z x) 0 =
      ∑ a ∈ range (p+1), (p.choose a:ℂ) • ((coeff:ℂ) •
        dressed L H K t x a (dressed L H K t x (p-a) v)) := by
  have hd : Differentiable ℂ (fun z => singleField L H K t x z v) :=
    (singleField_diff t x).clm_apply (differentiable_const v)
  rw [funext (pairField_eq t v x)]
  change iteratedDeriv p ((coeff:ℂ) • (fun z => singleField L H K t x z
    (singleField L H K t x z v))) 0 = _
  rw [iteratedDeriv_const_smul_field,
    iter_apply (singleField_diff t x) hd,smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [single_value_iter,single_iter,smul_comm]

theorem dressed_all_cont (n : ℕ) {f : ℂ → Full L H K} (hf : Continuous f) :
    Continuous (fun x => dressed L H K t x n (f x)) := by
  have h := uJet_cont t n hf
  have hh : Continuous (fun x => (n.factorial:ℂ) • uJet L H K t x n (f x)) :=
    (continuous_const (y := (n.factorial:ℂ))).smul h
  simpa only [uJet,LinearMap.smul_apply,← mul_smul,mul_inv_cancel₀ (fac_ne n),one_smul] using! hh

end FCI.Bose.Canonical
