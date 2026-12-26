module

public import FCI.PackTaylor
public import FCI.AbsentDegrees

/-!
# Taylor coefficients of a translated line and a translated contact
-/

@[expose] public section
noncomputable section
open Finset Real
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open _root_.FCI.Frame Fock Hol

variable {L H : ℕ} (t : Deformation) (v : Space L H)

def singleField (L H : ℕ) (t : Deformation) (x z : ℂ) :=
  shiftAmp x z • LinearMap.toContinuousLinearMap (mModes L H t (x+z) 0)

def uJet (L H : ℕ) (t : Deformation) (x : ℂ) (j : ℕ) : Endom L H :=
  (j.factorial:ℂ)⁻¹ • dressed L H t x j

def pairField (s x : ℂ) := viewed 2 (fun z => bx L H t z v) s x

def vJet (p : ℕ) (x : ℂ) := ((2:ℂ)^p)⁻¹ • tay (fun z => pairField t v z x) p

def triJet (p j : ℕ) (x : ℂ) := uJet L H t x j (vJet t v p x)

theorem singleField_diff (x : ℂ) : Differentiable ℂ (singleField L H t x) :=
  (amp_diff x).smul ((mode_clm t 0).comp (differentiable_id.const_add x))

theorem singleField_cont :
    Continuous (Function.uncurry (singleField L H t)) :=
  amp_joint.smul ((mode_clm t 0).continuous.comp (continuous_fst.add continuous_snd))

theorem singleField_tay (x : ℂ) (j : ℕ) :
    tay (singleField L H t x) j = LinearMap.toContinuousLinearMap (uJet L H t x j) := by
  ext1 w
  have he (z : ℂ) : singleField L H t x z w =
      ∑ i, (slide x (basisRow t i) z) • ((atten t i:ℂ) • down t i w) := by
    simp only [singleField,smul_apply,LinearMap.coe_toContinuousLinearMap',
      modes_expansion,smul_sum,slide,add_comm z x,mul_smul]
    exact sum_congr rfl fun i _ => by rw [smul_comm (atten t i:ℂ) (basisRow t i (x+z))]
  let A := ContinuousLinearMap.apply ℂ (Space L H) w
  have h := tay_map A (singleField_diff t (L := L) (H := H) x) j
  change tay (fun z => singleField L H t x z w) j = _ at h
  refine h.symm.trans ?_
  rw [funext he,tay_sum_fin (f := fun i z =>
    (slide x (basisRow t i) z) • ((atten t i:ℂ) • down t i w))
    (fun i _ => (slide_diff (basis_diff t i) x).smul_const _)]
  simp only [LinearMap.coe_toContinuousLinearMap',uJet,LinearMap.smul_apply,dressed,
    line_apply,smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [tay,iteratedDeriv_smul_const (slide_diff (basis_diff t i) x).contDiff.contDiffAt,
    basisJet,mul_smul,smul_comm _ (atten t i:ℂ)]

theorem uJet_cont (j : ℕ) {f : ℂ → Space L H} (hf : Continuous f) :
    Continuous (fun x => uJet L H t x j (f x)) := by
  have h := tay_cont (f := fun z x => singleField L H t x z)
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

theorem pair_charge : Charged L H t 2 (fun z => bx L H t z v) :=
  ⟨bx_diff t v,bx_shift t v⟩

theorem vJet_mass [NeZero L] [NeZero H] (p : ℕ) :
    pairWeight * ‖pack L H (vJet t v p)‖^2 = mContact t v / (2^p*p.factorial) := by
  let P := cm L H 2 (fun z => bx L H t z v)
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
  have h0 : pairWeight * ‖P 0‖^2 = mContact t v := by
    have hh : P 0 = pack L H (bn t v) := by
      unfold P cm
      congr 1
      exact funext fun x => viewed_origin _ _ _
    rw [hh,pack_norm L H (bn_cont t v)]
    simp only [bn_density,mContact,pairWeight]
  rw [he,norm_smul,mul_pow,norm_inv,norm_pow,Complex.norm_ofNat,hd,← h0]
  field_simp

end FCI.Box
