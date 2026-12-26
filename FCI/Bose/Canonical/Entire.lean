module

public import FCI.Bose.Canonical.Density

/-!
# Entire contact and its gauged translation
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

def cx (L H K : ℕ) (t : Twist) (z : ℂ) := mode K (fun i : SiteId L H => physical t i z)

def bx (L H K : ℕ) (t : Twist) (z : ℂ) := pair K (fun i : SiteId L H => physical t i z)

theorem bx_eq (t : Twist) (z : ℂ) (v : Full L H K) :
    bx L H K t z v = (coeff:ℂ) • cx L H K t z (cx L H K t z v) := rfl

theorem cx_turn (t : Twist) (z : ℂ) (j : Site) :
    cx L H K t (z+wind L H j) = mult t L H j z • cx L H K t z := by
  rw [cx,cx,← mode_scale]
  congr 1
  funext i
  rw [Pi.smul_apply,smul_eq_mul,physical,large_add,wind_large,periods_pos,assay_turn,
    physical,mult,mul_left_comm]

theorem bx_turn (t : Twist) (z : ℂ) (j : Site) (v : Full L H K) :
    bx L H K t (z+wind L H j) v = mult t L H j z ^ 2 • bx L H K t z v := by
  simp only [bx_eq,cx_turn,LinearMap.smul_apply,map_smul,smul_smul,sq]
  congr 1
  ring

theorem cx_diff (L H K : ℕ) (t : Twist) :
    Differentiable ℂ (fun z => LinearMap.toContinuousLinearMap (cx L H K t z)) := by
  simp only [cx,mode,map_sum,map_smul]
  exact Differentiable.fun_sum fun i _ => (physical_diff t i).smul_const _

theorem cx_dyn (t : Twist) {f : ℂ → ℂ} {w : ℂ → Full L H K}
    (hf : Differentiable ℂ f) (hw : Differentiable ℂ w) :
    Differentiable ℂ (fun x => cx L H K t (f x) (w x)) :=
  ((cx_diff L H K t).comp hf).clm_apply hw

theorem bx_diff (t : Twist) (v : Full L H K) :
    Differentiable ℂ (fun x => bx L H K t x v) :=
  (cx_dyn t differentiable_id (cx_dyn t differentiable_id (differentiable_const v))).const_smul _

theorem row_eq (t : Twist) (x : ℂ) :
    row L H K t x = (envelopeAt (small x):ℂ) • cx L H K t (small x) := by
  rw [row,cx,← mode_scale]
  congr 1
  funext i
  rw [Pi.smul_apply,smul_eq_mul,probe,physical,large_small]

theorem removed_eq (t : Twist) (v : Full L H K) (x : ℂ) :
    removed t v x = (envelopeAt (small x):ℂ)^2 • bx L H K t (small x) v := by
  change (coeff:ℂ) • row L H K t x (row L H K t x v) = _
  rw [row_eq,LinearMap.smul_apply,LinearMap.smul_apply,map_smul,bx_eq]
  simp only [smul_smul,sq]
  congr 1
  ring

end FCI.Bose.Canonical
