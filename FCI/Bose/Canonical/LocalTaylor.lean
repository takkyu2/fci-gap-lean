module

public import FCI.Bose.Canonical.RelativeThree
public import FCI.LocalTaylor

/-!
# Local holomorphic modes and contact Taylor norms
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

def physicalJet (t : Twist) (x : ℂ) (j : ℕ) (i : SiteId L H) :=
  iteratedDeriv j (slide x (physical t i)) 0

def dressed (L H K : ℕ) (t : Twist) (x : ℂ) (j : ℕ) :=
  mode K (physicalJet (L := L) (H := H) t x j)

def singleField (L H K : ℕ) (t : Twist) (x z : ℂ) :=
  shiftAmp x z • LinearMap.toContinuousLinearMap (cx L H K t (x+z))

def uJet (L H K : ℕ) (t : Twist) (x : ℂ) (j : ℕ) : Act (SiteId L H) K :=
  (j.factorial:ℂ)⁻¹ • dressed L H K t x j

def pairField (s x : ℂ) := viewed 2 (fun z => bx L H K t z v) s x

def vJet (p : ℕ) (x : ℂ) := ((2:ℂ)^p)⁻¹ • tay (fun z => pairField t v z x) p

def triJet (p j : ℕ) (x : ℂ) := uJet L H K t x j (vJet t v p x)

theorem singleField_diff (x : ℂ) : Differentiable ℂ (singleField L H K t x) :=
  (amp_diff x).smul ((cx_diff L H K t).comp (differentiable_id.const_add x))

theorem singleField_cont :
    Continuous (Function.uncurry (singleField L H K t)) :=
  amp_joint.smul ((cx_diff L H K t).continuous.comp (continuous_fst.add continuous_snd))

theorem singleField_tay (x : ℂ) (j : ℕ) :
    tay (singleField L H K t x) j = LinearMap.toContinuousLinearMap (uJet L H K t x j) := by
  ext1 w
  let A := ContinuousLinearMap.apply ℂ (Full L H K) w
  have h := tay_map A (singleField_diff t (L := L) (H := H) (K := K) x) j
  change tay (fun z => singleField L H K t x z w) j = _ at h
  refine h.symm.trans ?_
  have he (z : ℂ) : singleField L H K t x z w = ∑ i,
      slide x (physical t i) z • down K i w := by
    simp only [singleField,smul_apply,LinearMap.coe_toContinuousLinearMap',cx,mode,
      LinearMap.sum_apply,LinearMap.smul_apply,smul_sum,slide,add_comm z x,mul_smul]
  rw [funext he,tay_sum_fin (f := fun i z => slide x (physical t i) z • down K i w)
    (fun i _ => (slide_diff (physical_diff t i) x).smul_const _)]
  simp only [LinearMap.coe_toContinuousLinearMap',uJet,LinearMap.smul_apply,dressed,
    mode,LinearMap.sum_apply,smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [tay,iteratedDeriv_smul_const (slide_diff (physical_diff t i) x).contDiff.contDiffAt]
  rfl

theorem uJet_cont (j : ℕ) {f : ℂ → Full L H K} (hf : Continuous f) :
    Continuous (fun x => uJet L H K t x j (f x)) := by
  have h := tay_cont (f := fun z x => singleField L H K t x z)
    ((singleField_cont t).comp continuous_swap) (singleField_diff t) j
  simp only [singleField_tay] at h
  exact h.clm_apply hf

theorem pairField_diff (x : ℂ) : Differentiable ℂ (fun s => pairField t v s x) :=
  viewed_diff 2 (bx_diff t v) x

theorem pairField_cont : Continuous (Function.uncurry (pairField t v)) :=
  viewed_joint 2 (bx_diff t v).continuous

theorem vJet_cont (p : ℕ) : Continuous (vJet t v p) :=
  (continuous_const (y := ((2:ℂ)^p)⁻¹)).smul (tay_cont (pairField_cont t v) (pairField_diff t v) p)

theorem triJet_cont (p j : ℕ) : Continuous (triJet t v p j) :=
  uJet_cont t j (vJet_cont t v p)

theorem pair_charge : Charged L H t 2 (fun z => bx L H K t z v) :=
  ⟨bx_diff t v,fun x j => bx_turn t x j v⟩

theorem vJet_mass [NeZero L] [NeZero H] (p : ℕ) :
    weight * ‖pack L H (vJet t v p)‖^2 = contact t v / (2^p*p.factorial) := by
  let P := cm L H 2 (fun z => bx L H K t z v)
  have he : pack L H (vJet t v p) = ((2:ℂ)^p)⁻¹ • tay P p := by
    unfold vJet
    rw [pack_smul L H (tay_cont (pairField_cont t v) (pairField_diff t v) p),
      ← pack_tay L H (pairField_cont t v) (pairField_diff t v)]
    rfl
  have hd : ‖tay P p‖^2 = (2:ℝ)^p / p.factorial * ‖P 0‖^2 := by
    apply fixed_diag (cm_diff L H 2 (bx_diff t v))
    intro x y
    simpa only [Nat.cast_ofNat,Complex.ofReal_ofNat] using!
      (pair_charge t v).polarized (pair_charge t v) x y
  have h0 : weight * ‖P 0‖^2 = contact t v := by
    rw [show P 0 = pack L H (pairField t v 0) from rfl,
      pack_norm L H (f := pairField t v 0) (viewed_cont 2 (bx_diff t v).continuous 0),contact]
    simp only [pairField,viewed_origin,removed_eq]
  rw [he,norm_smul,mul_pow,norm_inv,norm_pow,Complex.norm_ofNat,hd,← h0]
  field_simp

end FCI.Bose.Canonical
