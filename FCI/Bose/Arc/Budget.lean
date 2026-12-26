module

public import FCI.Bose.Arc.Moments

/-!
# Four-boson symmetry and cost of the even certificate on a panel
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical.Arc

section
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Panel L H} {x y z : ℂ}
variable {v : Full L H K}
open JetSeries Radial

variable (t : Panel L H) (v : Full L H K)
open Cert (Index₂ orders u rot jointFact splitFact)
open EvenCert (dim)

def anchor (D : ℕ) := ∑ d ∈ range (D+1), fourMass t v d 0

def samePair (s : ℂ) := slice t v 0 (-2*s)

theorem samePair_diff : Differentiable ℂ (samePair t v) :=
  (slice_diff t v 0).comp (differentiable_id.const_mul (-2))

theorem anchor_mode (d : ℕ) :
    fourMass t v d 0 = weight * Hol.mass 1 (samePair t v) d := by
  have he : relColumn t v d 0 = tay (slice t v 0) d := by
    simpa only [Nat.add_zero] using mixed_column t v d 0
  unfold samePair
  rw [fourMass,relGram_diag,Hol.mass,tay_scale (slice_diff t v 0)]
  simp only [mul_zero,he,Cert.u,splitFact,Nat.factorial_zero,Nat.cast_one,Nat.sub_zero,
    one_mul,pow_zero,div_one,one_pow,norm_smul,norm_pow,norm_neg,Complex.norm_ofNat,
    mul_pow,pow_right_comm (2:ℝ) d 2]
  rw [show (2:ℝ)^2 = 4 by norm_num]
  field_simp

theorem near_density [NeZero L] [NeZero H] (s : ℂ) :
    nearWeight s * dblMean t v s =
      99/100 * weight^2 * gauss (8193/8192) (samePair t v) s := by
  have hs : shape t v (-(s+s)) (s-s) = samePair t v s := by
    rw [samePair,slice,tay,iteratedDeriv_zero,Nat.factorial_zero,Nat.cast_one,inv_one,one_smul,
      show -2*s = -(s+s) by ring,sub_self]
  rw [nearWeight,dblMean_eq,quadMean_relative,hs,gauss,sub_self,
    show -(s+s) = -2*s by ring,bell,bell,bell,bell,norm_zero,zero_pow (by decide : 2 ≠ 0),
    mul_zero,exp_zero,norm_mul,norm_neg,Complex.norm_ofNat]
  rw [show -(8193/8192)*‖s‖^2 = -(1/8192)*‖s‖^2 + -(1/4)*(2*‖s‖)^2 by ring,exp_add]
  ring

theorem anchor_weight {d : ℕ} (hd : d ≤ 17) :
    9/10 * fourMass t v d 0 ≤ 99/100 * weight^2 *
      (π/(8193/8192) * Hol.mass (8193/8192) (samePair t v) d) := by
  have he : (9/10:ℝ) ≤ 99/100 / (8193/8192)^(d+1) := by
    refine le_trans (b := 99/100 / (8193/8192:ℝ)^18) (by norm_num)
      (div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by omega)))
  rw [anchor_mode]
  refine (mul_le_mul_of_nonneg_right he
    (mul_nonneg weight_pos.le (Hol.mass_nn (by norm_num) _ _))).trans_eq ?_
  rw [Hol.mass,Hol.mass,one_pow,pow_succ]
  have := pi_pos
  unfold weight
  field_simp

theorem anchor_lower [NeZero L] [NeZero H] : 9/10 * anchor t v 17 ≤ near t v := by
  have hp : 0 < 99/100 * weight^2 := by have := weight_pos; positivity
  have hi : Integrable (gauss (8193/8192) (samePair t v)) := by
    have hu := (dbl_weight t v near_int (fun s => (near_pos s).le)).div_const
      (99/100 * weight^2)
    simpa only [near_density, mul_div_cancel_left₀ _ hp.ne'] using hu
  simp only [near,near_density,integral_const_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (gauss_lower (samePair_diff t v) (by norm_num) hi (17+1)) hp.le)
  rw [anchor,mul_sum,mul_sum]
  exact sum_le_sum fun d hd => anchor_weight t v (Nat.le_of_lt_succ (mem_range.mp hd))

theorem anchor_nn (D : ℕ) : 0 ≤ anchor t v D := sum_nonneg (fun _ _ => fourMass_nn ..)
end

section
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Panel L H} {x y z : ℂ}
variable {v : Full L H K}
open JetSeries Radial

variable (t : Panel L H) (v : Full L H K)
open Cert (Index₂ orders u rot jointFact splitFact)
open EvenCert (dim)

def monomial4 (a b c e : ℕ) (x : ℂ) :=
  (coeff:ℂ) • dressed L H K t x a (dressed L H K t x b
    (dressed L H K t x c (dressed L H K t x e v)))

theorem monomial4_cont (a b c e : ℕ) : Continuous (monomial4 t v a b c e) :=
  (dressed_all_cont t a (dressed_all_cont t b (dressed_all_cont t c
    (dressed_all_cont t e (f := fun _ => v) continuous_const)))).const_smul (coeff:ℂ)

def symTest (z : Cloud L H K) (a b c e : ℕ) :=
  ip z (pack L H (monomial4 t v a b c e))

theorem sym_test (z : Cloud L H K) : EvenCert.Symmetric (symTest t v z) := by
  constructor <;> intro a b c e <;> unfold symTest <;> congr 2 <;>
    funext x <;> unfold monomial4
  · rw [dressed_comm t x b a]
  · rw [dressed_comm t x c b]
  · rw [dressed_comm t x e c]

theorem monomial4_order (x : ℂ) (a b j k : ℕ) :
    monomial4 t v k j a b x = monomial4 t v a b j k x := by
  unfold monomial4
  have h := dressed_comm (K := K) (L := L) (H := H) t x
  rw [h k j,h k a,h k b,h j a,h j b]

def pairDeriv (x : ℂ) (p : ℕ) :=
  iteratedDeriv p (fun z => pairField t v z x) 0

theorem raw_fourJet (x : ℂ) (p j k : ℕ) :
    (((2^p * p.factorial * ((j.factorial:ℝ) * k.factorial):ℝ):ℂ) • fourJet t v p j k x) =
      dressed L H K t x k (dressed L H K t x j (pairDeriv t v x p)) := by
  simp only [fourJet,triJet,uJet,LinearMap.smul_apply,vJet,tay,pairDeriv,
    map_smul,← mul_smul,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast,
    Complex.ofReal_ofNat]
  conv_rhs => rw [← one_smul ℂ (dressed ..)]
  congr 1
  field_simp [fac_ne p,fac_ne j,fac_ne k]

theorem raw_column {d p j k : ℕ} (h : p+j+k=d) :
    (jointFact d ⟨p,j⟩:ℂ) • fourColumn t v d ⟨p,j⟩ =
      ∑ a ∈ range (p+1), (p.choose a:ℂ) • pack L H (monomial4 t v a (p-a) j k) := by
  simp only [fourColumn,jointFact,splitFact,show d-p-j=k by omega]
  rw [← pack_smul L H (fourJet_cont t v p j k)]
  simp only [raw_fourJet,pairDeriv,pairField_iter,map_sum,map_smul]
  change pack L H (fun x => ∑ a ∈ range (p+1), (p.choose a:ℂ) •
    monomial4 t v k j a (p-a) x) = _
  simp only [monomial4_order t v _ _ _ j k]
  rw [pack_fin L H (f := fun a x => (p.choose a:ℂ) • monomial4 t v a (p-a) j k x)
    (fun a _ => (monomial4_cont ..).const_smul (p.choose a:ℂ))]
  exact sum_congr rfl fun a _ => pack_smul L H (monomial4_cont ..) _

theorem supported {d : ℕ} (hd : d ≤ 17) :
    EvenCert.Supported d (fun h => slaterColumn t v d (2*h)) := by
  intro z
  refine ⟨symTest t v z,sym_test t v z,fun h hh => ?_⟩
  change ip z (slaterColumn t v d (2*h)) = _
  rw [EvenCert.tested_sum,slaterColumn,ip_sum']
  refine sum_congr rfl fun i hi => ?_
  have hp := Cert.orders_mem.mp hi
  have he : i.1+i.2+(d-i.1-i.2)=d := by omega
  have hr : 2*h ≤ d := by simp only [mem_range,dim] at hh; omega
  rw [mul_comm (jointFact d i),Complex.ofReal_mul,mul_smul,raw_column t v he,ip_right,ip_sum',
    Cert.rot_eq hr le_rfl (by omega) hp]
  congr 1
  exact sum_congr rfl fun a _ => by rw [← Complex.ofReal_natCast,ip_right]; rfl
end

section
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Panel L H} {x y z : ℂ}
variable {v : Full L H K}
open JetSeries Radial

variable (t : Panel L H) (v : Full L H K)
open Cert (Index₂ orders u rot jointFact splitFact)
open EvenCert (dim)

def matrixCost (d : ℕ) := ∑ h ∈ range (dim d), ∑ g ∈ range (dim d),
    Cert.fourScale d * (EvenCert.scaledC EvenCert.rows d h g:ℝ) * relGram t v d h g

def rawGram (d : ℕ) :=
  EvenCert.base weight (fun h => slaterColumn t v d (2*h))

theorem relGram_eq (d h g : ℕ) :
    relGram t v d h g = EvenCert.normGram d h g (rawGram t v d) := by
  rw [relGram,relColumn,relColumn,ip_left,ip_right,EvenCert.normGram,rawGram,EvenCert.base]
  ring

theorem cost_upper {d : ℕ} (hd : d ≤ 17) :
    matrixCost t v d ≤ 1/40000 * (∑ h ∈ range (dim d), fourMass t v d h)
      + 4/5 * fourMass t v d 0 := by
  simp only [fourMass,matrixCost,relGram_eq,rawGram]
  exact EvenCert.cost_tax weight_pos.le hd (supported t v hd)

theorem budget [NeZero L] [NeZero H] :
    ∑ d ∈ range 18, matrixCost t v d ≤
      EvenCert.quadCost * fourth t v + 9/10 * near t v := by
  have h : ∑ d ∈ range 18, matrixCost t v d ≤
      1/40000 * fourTrace t v 17 + 4/5 * anchor t v 17 := by
    rw [fourTrace,anchor,mul_sum,mul_sum (a := 4/5),← sum_add_distrib]
    exact sum_le_sum fun d hd => cost_upper t v (Nat.le_of_lt_succ (mem_range.mp hd))
  exact h.trans (add_le_add (trace_upper t v)
    (by linarith only [anchor_lower t v,near_nn t v]))
end

section
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Panel L H} {x y z u : ℂ}
variable {v : Full L H K}
open JetSeries Radial

variable (t : Panel L H) (v : Full L H K)
open Cert (Good Row Block acc acc_congr acc_left acc_right unitScale)
open Cert (mix)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def blockKet (s : ℕ) (b : Cert.Block) (x : ℂ) :=
  Cert.mix b fun p => triJet t v p (s+b.i-p) x

def blockCloud (s : ℕ) (b : Cert.Block) := pack L H (blockKet t v s b)

theorem blockKet_cont (s : ℕ) (b : Cert.Block) : Continuous (blockKet t v s b) :=
  Cert.mix_cont (f := fun p => triJet t v p (s+b.i-p)) fun p => triJet_cont t v p (s+b.i-p)

theorem blockCloud_eq (s : ℕ) (b : Cert.Block) :
    blockCloud t v s b = Cert.mix b (threeColumn t v (s+b.i)) :=
  pack_mix L H b (f := fun p => triJet t v p (s+b.i-p)) (fun p => triJet_cont t v p (s+b.i-p))

variable [NeZero L] [NeZero H]

theorem mix_three {r : Cert.Row} (hr : Cert.Good r) {b : Cert.Block} (hb : b ∈ r.blocks)
    {p : ℕ} (hp : p ≤ r.t+b.i) :
    weight * ip (blockCloud t v r.t b) (threeColumn t v (r.t+b.i) p) =
      ∑ z ∈ range (r.t+b.i+1), (Cert.threeVec r.t b z:ℝ) *
        (Cert.I₃ z (r.t+b.i) p * triScale (r.t+b.i) z * threeMass t v z) := by
  rw [blockCloud_eq]
  refine Cert.mix_ip b (g := fun z i => Cert.I₃ z (r.t+b.i) i)
    (hr.entries _ hb) fun i hi => ?_
  rw [threeGram t v _ hi hp]
  simp only [mul_assoc]

theorem norm_three {r : Cert.Row} (hr : Cert.Good r) {b : Cert.Block} (hb : b ∈ r.blocks) :
    weight * ‖blockCloud t v r.t b‖^2 =
      ∑ z ∈ range (r.t+b.i+1), (Cert.threeVec r.t b z:ℝ) *
        (Cert.threeVec r.t b z * triScale (r.t+b.i) z * threeMass t v z) := by
  rw [← ip_self]
  conv_lhs => rhs; arg 1; rw [blockCloud_eq]
  refine Cert.mix_ip b (g := fun z i => Cert.I₃ z (r.t+b.i) i)
    (hr.entries _ hb) fun i hi => ?_
  rw [ip_swap,mix_three t v hr hb hi]
  exact sum_congr rfl fun z _ => by ring


variable (ε : ℝ)

def blockSpend (r : Row) (b : Block) :=
  weight * (2 * r.ell * ip (blockCloud t v r.t b) (threeColumn t v (r.t+b.i) r.t)
    + ((b.i.factorial:ℝ)⁻¹+ε) * ‖blockCloud t v r.t b‖^2)

def threeSpend := acc EvenCert.rows fun r =>
  unitScale r.t * acc r.blocks (blockSpend t v ε r)

theorem blockSpend_eq {r : Row} (hr' : r ∈ EvenCert.rows) {b : Block} (hb : b ∈ r.blocks) :
    unitScale r.t * blockSpend t v ε r b =
      ∑ z ∈ range 12, Cert.blockPrice r b z ε * threeMass t v z := by
  have hr := EvenCert.good hr'
  have hu : r.t+b.i ≤ 11 := by
    have h₁ := (EvenCert.bounds hr').1
    have h₂ := ((EvenCert.bounds hr').2.2 b hb).1
    omega
  rw [← sum_subset (range_mono (Nat.succ_le_succ hu)) (by
    intro z hz hn
    simp only [mem_range] at hn
    simp only [Cert.blockPrice,ite_eq_right (show ¬ z ≤ r.t+b.i by omega),zero_mul])]
  rw [blockSpend,mul_add weight,mul_left_comm weight,
    mix_three t v hr hb (Nat.le_add_right _ _),mul_left_comm weight,norm_three t v hr hb]
  simp only [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun z hz => ?_
  rw [Cert.blockPrice,ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hz))]
  ring

theorem threeSpend_eq :
    threeSpend t v ε = ∑ z ∈ range 12, EvenCert.threePrice z ε * threeMass t v z := by
  unfold threeSpend
  trans acc EvenCert.rows (fun r => acc r.blocks (fun b =>
    ∑ z ∈ range 12, Cert.blockPrice r b z ε * threeMass t v z))
  · refine acc_congr fun r hr => ?_
    rw [acc_left]
    exact acc_congr fun b hb => blockSpend_eq t v ε hr hb
  simp only [acc,sum_comm (s := univ) (t := range 12),EvenCert.threePrice,Cert.rowPrice,sum_mul]

theorem threeSpend_bound (he : EvenCert.Fits ε) :
    threeSpend t v ε ≤ singleCost t v + EvenCert.tripleCost * third t v := by
  rw [threeSpend_eq]
  exact price_bound t v he
end

end FCI.Bose.Canonical.Arc
