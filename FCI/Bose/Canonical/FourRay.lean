module

public import FCI.Bose.Canonical.Upper
public import FCI.FourRay

/-!
# Three independent holomorphic displacements for two spectators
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
open Cert (orders Index₂)

def fourJet (p j k : ℕ) (x : ℂ) := uJet L H K t x k (triJet t v p j x)

def fourColumn (T : ℕ) (i : Index₂) :=
  pack L H (fourJet t v i.1 i.2 (T-i.1-i.2))

def fourRay (X Y Z z x : ℂ) :=
  singleField L H K t x (Z*z) (triRay t v X Y z x)

def fourVec (X Y Z z : ℂ) := pack L H (fourRay t v X Y Z z)

theorem fourJet_cont (p j k : ℕ) : Continuous (fourJet t v p j k) :=
  uJet_cont t k (triJet_cont t v p j)

theorem fourRay_cont (X Y Z : ℂ) :
    Continuous (Function.uncurry (fourRay t v X Y Z)) :=
  ((singleField_cont t).comp (continuous_snd.prodMk
    ((continuous_const (y := Z)).mul continuous_fst))).clm_apply (triRay_cont t v X Y)

theorem fourRay_diff (X Y Z x : ℂ) :
    Differentiable ℂ (fun z => fourRay t v X Y Z z x) :=
  ((singleField_diff t x).comp (differentiable_id.const_mul Z)).clm_apply (triRay_diff t v X Y x)

theorem fourVec_diff (X Y Z : ℂ) : Differentiable ℂ (fourVec t v X Y Z) :=
  pack_diff L H (fourRay_cont t v X Y Z) (fourRay_diff t v X Y Z)

theorem fourRay_tay (X Y Z x : ℂ) (T : ℕ) :
    tay (fun z => fourRay t v X Y Z z x) T =
      ∑ i ∈ orders T, (X^i.1 * Y^i.2 * Z^(T-i.1-i.2)) •
        fourJet t v i.1 i.2 (T-i.1-i.2) x := by
  have hf : Differentiable ℂ (fun z => singleField L H K t x (Z*z)) :=
    (singleField_diff t x).comp (differentiable_id.const_mul Z)
  unfold fourRay
  rw [tay_apply hf (triRay_diff t v X Y x),
    ← Cert.orders_swap T (fun p j k => (X^p * Y^j * Z^k) • fourJet t v p j k x)]
  refine sum_congr rfl fun k _ => ?_
  rw [ray_single,triRay_tay,map_sum,smul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [map_smul,smul_comm,← mul_smul]
  rfl

theorem fourVec_tay (X Y Z : ℂ) (T : ℕ) :
    tay (fourVec t v X Y Z) T =
      ∑ i ∈ orders T, (X^i.1 * Y^i.2 * Z^(T-i.1-i.2)) • fourColumn t v T i := by
  unfold fourVec
  rw [pack_tay L H (fourRay_cont t v X Y Z) (fourRay_diff t v X Y Z)]
  simp only [fourRay_tay]
  let c (i : Index₂) := X^i.1 * Y^i.2 * Z^(T-i.1-i.2)
  rw [pack_fin L H (f := fun i x => c i • fourJet t v i.1 i.2 (T-i.1-i.2) x)
    (fun i _ => (fourJet_cont t v _ _ _).const_smul (c i))]
  exact sum_congr rfl fun i _ => pack_smul L H (fourJet_cont ..) _

end FCI.Bose.Canonical
