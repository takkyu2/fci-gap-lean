module

public import FCI.Bose.Arc.Three

/-!
# Taylor coefficients and the absent first relative mode
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical.Arc

section
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Panel L H} {x y z u : ℂ}
variable {v : Full L H K}
open JetSeries Radial

variable (t : Panel L H) (v : Full L H K)

def physicalJet (t : Panel L H) (x : ℂ) (j : ℕ) (i : SiteId L H) :=
  iteratedDeriv j (slide x (physical t i)) 0

def dressed (L H K : ℕ) (t : Panel L H) (x : ℂ) (j : ℕ) :=
  mode K (physicalJet (L := L) (H := H) t x j)

def singleField (L H K : ℕ) (t : Panel L H) (x z : ℂ) :=
  shiftAmp x z • LinearMap.toContinuousLinearMap (cx L H K t (x+z))

def uJet (L H K : ℕ) (t : Panel L H) (x : ℂ) (j : ℕ) : Act (SiteId L H) K :=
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
end

section
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Panel L H} {x y z u : ℂ}
variable {v : Full L H K}
open JetSeries Radial

variable (t : Panel L H) (v : Full L H K)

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
end

section
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Panel L H} {x y z u : ℂ}
variable {v : Full L H K}
open JetSeries Radial

variable (t : Panel L H) (v : Full L H K)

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
end

section
open Box MeasureTheory Hol Radial Metric
open Set (Ioi)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable [CompleteSpace E] {F : ℂ → E} {C : ℝ}

theorem plane_series (h : Growth F C) (hf : Differentiable ℂ F)
    (hc : Continuous (antipode F)) (hi : Integrable (antipode F)) :
    HasSum (fun n => ∫ r in Ioi (0:ℝ), (term F n r:ℂ)) (∫ z, antipode F z) := by
  have hu := hasSum_integral_of_summable_integral_norm
    (F := fun n r => (term F n r:ℂ)) (μ := volume.restrict (Ioi (0:ℝ)))
    (fun n => (term_int F n).ofReal)
    ((h.summable hf).mul_left (2*π) |>.of_nonneg_of_le
      (fun _ => integral_nonneg fun _ => norm_nonneg _) (term_abs F))
  rw [Radial.plane hc hi]
  convert hu using 1
  symm
  exact setIntegral_congr_fun measurableSet_Ioi fun r hr => (angular hf hr).tsum_eq

open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Panel L H} {x y z u : ℂ}
variable {v : Full L H K}
open JetSeries Radial

variable (t : Panel L H) (v : Full L H K)

theorem singleCost_series [NeZero L] [NeZero H] :
    HasSum (fun n => EvenCert.signedCoeff n * threeMass t v n) (singleCost t v) := by
  obtain ⟨C,hc⟩ := growth_three t v
  have hd := fThree_diff t v
  have h : Continuous (antipode (fThree t v)) :=
    (continuous_const.mul (Complex.continuous_ofReal.comp (bell_cont (4/3)))).mul
      ((hd.continuous.comp continuous_neg).inner (𝕜 := ℂ) hd.continuous)
  have hi := averagedSingle_int t v
  rw [funext (exchange_relative t v)] at hi
  rw [singleCost_plane,funext (exchange_relative t v)]
  have he := (Complex.reCLM.hasSum (plane_series hc hd h hi)).mul_left (2*weight^2)
  simp only [Complex.reCLM_apply,integral_complex_ofReal,Complex.ofReal_re,term_value] at he
  exact he
end

section
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Panel L H} {x y z u : ℂ}
variable {v : Full L H K}
open JetSeries Radial

variable (t : Panel L H) (v : Full L H K)
variable [NeZero L] [NeZero H]

theorem threeGram_direction (T : ℕ) (a b : ℝ) :
    weight * ip
        (∑ p ∈ range (T+1), ((a^p:ℝ):ℂ) • threeColumn t v T p)
        (∑ p ∈ range (T+1), ((b^p:ℝ):ℂ) • threeColumn t v T p) =
      ∑ z ∈ range (T+1), ((a-2)^z*(a+1)^(T-z)) * ((b-2)^z*(b+1)^(T-z)) *
        triScale T z * threeMass t v z := by
  let P (x : ℝ) := fun z : ℂ => triVec t v (x/2*z) (1*z)
  have hd (x : ℝ) : Differentiable ℂ (P x) :=
    pack_diff L H (triRay_cont t v x 1) (triRay_diff t v x 1)
  have he (x : ℝ) : tay (P x) T = ∑ p ∈ range (T+1),
      ((x^p:ℝ):ℂ) • threeColumn t v T p := by
    simpa only [P,one_pow,mul_one,Complex.ofReal_pow] using triRay_column t v x 1 T
  have hh (x y : ℂ) : ⟪P a x,P b y⟫_ℂ =
      Complex.exp ((((a+1)*(b+1)/3:ℝ):ℂ)*conj x*y) *
      ⟪fThree t v (((a-2)/2:ℝ)*x),fThree t v (((b-2)/2:ℝ)*y)⟫_ℂ := by
    unfold P
    rw [triVec_inner]
    simp only [map_mul,map_div₀,map_ofNat,map_one,Complex.conj_ofReal]
    push_cast
    ring_nf
  rw [← he,← he,ip_factor (hd a) (hd b) (fThree_diff t v) _ _ _ hh,mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [triScale_eq (Nat.le_of_lt_succ (mem_range.mp hz)),threeMass,Hol.mass]
  ring

theorem threeGram (T : ℕ) {p q : ℕ} (hp : p ≤ T) (hq : q ≤ T) :
    weight * ip (threeColumn t v T p) (threeColumn t v T q) =
      ∑ z ∈ range (T+1), (Cert.I₃ z T p:ℝ) * Cert.I₃ z T q *
        triScale T z * threeMass t v z := by
  have h (a b : ℝ) := threeGram_direction t v T a b
  have ha (b : ℝ) :
      weight * ip (threeColumn t v T p)
        (∑ q ∈ range (T+1), ((b^q:ℝ):ℂ) • threeColumn t v T q) =
      ∑ z ∈ range (T+1), (Cert.I₃ z T p:ℝ) * ((b-2)^z*(b+1)^(T-z)) *
        triScale T z * threeMass t v z := by
    apply Cert.unique (f := fun i => weight * ip (threeColumn t v T i)
      (∑ q ∈ range (T+1), ((b^q:ℝ):ℂ) • threeColumn t v T q))
      (g := fun i => ∑ z ∈ range (T+1), (Cert.I₃ z T i:ℝ) * ((b-2)^z*(b+1)^(T-z)) *
        triScale T z * threeMass t v z) _ hp
    intro a
    simp only [mul_sum]
    conv_rhs => rw [sum_comm]
    have hh := h a b
    simp only [ip_sum,ip_left,mul_sum] at hh
    refine Eq.trans (sum_congr rfl (fun i _ => mul_left_comm _ _ _)) (hh.trans ?_)
    refine sum_congr rfl fun i hi => ?_
    have e := Cert.I₃_form (Nat.le_of_lt_succ (mem_range.mp hi)) a 1
    simp only [one_pow,mul_one] at e
    rw [e]
    simp only [sum_mul,mul_assoc]
  apply Cert.unique (f := fun j => weight * ip (threeColumn t v T p) (threeColumn t v T j))
    (g := fun j => ∑ z ∈ range (T+1), (Cert.I₃ z T p:ℝ) * Cert.I₃ z T j *
      triScale T z * threeMass t v z) _ hq
  intro b
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  have hh := ha b
  simp only [ip_sum',ip_right,mul_sum] at hh
  refine Eq.trans (sum_congr rfl (fun i _ => mul_left_comm _ _ _)) (hh.trans ?_)
  refine sum_congr rfl fun i hi => ?_
  have e := Cert.I₃_form (Nat.le_of_lt_succ (mem_range.mp hi)) b 1
  simp only [one_pow,mul_one] at e
  rw [e]
  simp only [sum_mul,mul_sum]
  exact sum_congr rfl fun _ _ => by ring
end

section
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Panel L H} {x y z u : ℂ}
variable {v : Full L H K}
open JetSeries Radial

variable (t : Panel L H) (v : Full L H K)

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
end

end FCI.Bose.Canonical.Arc
