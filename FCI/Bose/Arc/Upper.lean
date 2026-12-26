module

public import FCI.Bose.Arc.Means
public import FCI.Bose.Arc.Ray

/-!
# Upper moments and the four-particle expansion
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

open EvenCert
variable [NeZero L] [NeZero H]

theorem tail :
    ∑ n ∈ range 12, EvenCert.signedCoeff n * threeMass t v n ≤
      singleCost t v + EvenCert.tripleCost * third t v := by
  have ht := (singleCost_series t v).tendsto_sum_nat.add_const (EvenCert.tripleCost * third t v)
  apply ge_of_tendsto ht
  filter_upwards [eventually_ge_atTop 12] with N hN
  refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left
    (third_lower t v N) price_three.1) _)
  rw [mul_sum,← sum_add_distrib]
  have hw (n : ℕ) : 0 ≤ w₃ n := by unfold w₃ EvenCert.t; norm_num
  refine (sum_le_sum (s := range 12) (fun n _ => le_add_of_nonneg_right
    (mul_nonneg price_three.1 (mul_nonneg (hw n) (threeMass_nn t v n))))).trans ?_
  apply sum_le_sum_of_subset_of_nonneg (range_mono hN)
  intro n _ hn
  rw [← mul_assoc,← add_mul]
  exact mul_nonneg (neg_le_iff_add_nonneg'.mp (tri_tail n (le_of_not_gt (mt mem_range.mpr hn))))
    (threeMass_nn ..)

theorem price_bound {ε : ℝ} (hf : Fits ε) :
    ∑ n ∈ range 12, EvenCert.threePrice n ε * threeMass t v n ≤
      singleCost t v + EvenCert.tripleCost * third t v := by
  refine le_trans ?_ (tail t v)
  apply sum_le_sum
  intro n hn
  by_cases he : n = 1
  · simp [he,threeMass_absent]
  exact mul_le_mul_of_nonneg_right (hf n ⟨Nat.le_of_lt_succ (mem_range.mp hn),he⟩)
    (threeMass_nn ..)
end

section
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Panel L H} {x y z u : ℂ}
variable {v : Full L H K}
open JetSeries Radial

variable [NeZero L] [NeZero H] {t : Panel L H}

theorem third_upper (hs : Sampled L H t) (hn : n < K) (hv : Below n v) :
    third t v ≤ 21 * contact t v + 6/5 * near t v := by
  have h := take_count t v (f := triMean t v)
    (fun _ => mul_nonneg weight_pos.le (integral_nonneg (fun _ => sq_nonneg _)))
    (triMean_upper hs hn hv)
  unfold third
  linarith only [h,counted_upper t v,near_nn t v]

theorem quad_count (hs : Sampled L H t) (hn : n < K) (hv : Below n v) (u : ℂ) :
    (∫ s, countWeight s * quadMean t v u s) ≤
      (44 * contact t v + 31/10 * counted t v) + 62 * dblMean t v u := by
  have h (s : ℂ) : quadMean t v u s ≤ (11/5 * contact t v + 31/10 * dblMean t v u) +
      31/10 * dblMean t v s :=
    (quadMean_upper hs hn hv u s).trans_eq (by ring)
  exact (take_count t v (quadMean_nn t v u) h).trans_eq (by ring)

theorem fourth_upper (hs : Sampled L H t) (hn : n < K) (hv : Below n v) :
    fourth t v ≤ 880 * contact t v + 70 * near t v := by
  have h := take_count t v (fun u => integral_nonneg
    (fun s => mul_nonneg (count_pos s).le (quadMean_nn t v u s))) (quad_count hs hn hv)
  unfold fourth
  linarith only [h,counted_upper t v,near_nn t v]
end

section
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Panel L H} {x y z u : ℂ}
variable {v : Full L H K}
open JetSeries Radial

variable (t : Panel L H) (v : Full L H K)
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
end

section
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Panel L H} {x y z u : ℂ}
variable {v : Full L H K}
open JetSeries Radial

variable (t : Panel L H) (v : Full L H K)

def relativeFour (A B z x : ℂ) :=
  cx L H K t (x+((-A-2*B)/4*z)) (cx L H K t (x+((-A+2*B)/4*z))
    (bx L H K t (x+(A/4*z)) v))

def fFour (A B : ℂ) := fourVec t v (A/2) ((-A+2*B)/4) ((-A-2*B)/4)

theorem fFour_diff (A B : ℂ) : Differentiable ℂ (fFour t v A B) :=
  fourVec_diff t v _ _ _

theorem relativeFour_charged (A B z : ℂ) : Charged L H t 4 (relativeFour t v A B z) := by
  constructor
  · exact cx_dyn t (differentiable_id.add_const _) (cx_dyn t (differentiable_id.add_const _)
      ((bx_diff t v).comp (differentiable_id.add_const _)))
  intro x j
  let b := (-A-2*B)/4*z
  let a := (-A+2*B)/4*z
  let s := A/4*z
  have he : mult t L H j (x+b) * (mult t L H j (x+a) *
      mult t L H j (x+s)^2) = mult t L H j x ^ 4 := by
    rw [twist_add,twist_add t L H j x a,twist_add t L H j x s,mul_pow,← Complex.exp_nat_mul]
    generalize mult t L H j x = c
    have hh : Complex.exp (conj (wind L H j)*b) * Complex.exp (conj (wind L H j)*a) *
        Complex.exp ((2:ℕ)*(conj (wind L H j)*s)) = 1 := by
      rw [← Complex.exp_add,← Complex.exp_add]
      unfold a b s
      push_cast
      ring_nf
      exact Complex.exp_zero
    linear_combination c^4 * hh
  rw [relativeFour,relativeFour,add_right_comm x (wind L H j),
    add_right_comm x (wind L H j) a,add_right_comm x (wind L H j) s,cx_turn,cx_turn,
    bx_turn,LinearMap.smul_apply,LinearMap.smul_apply,map_smul,map_smul,map_smul,
    ← mul_smul (mult t L H j (x+a)),← mul_smul,he]

theorem fourVec_center (X Y Z z : ℂ) :
    fourVec t v X Y Z z =
      cm L H 4 (relativeFour t v (X-(Y+Z)) (Y-Z) z) ((X+(Y+Z))/4*z) := by
  have he (x : ℂ) : shiftAmp x (Z*z) * (shiftAmp x (X/2*z)^2 * shiftAmp x (Y*z)) =
      shiftAmp x ((X+(Y+Z))/4*z)^4 := by
    simp only [shiftAmp,← Complex.exp_nat_mul,← Complex.exp_add]
    congr 1
    push_cast
    ring
  unfold fourVec cm
  congr 1
  funext x
  rw [fourRay,triRay,tri,singleField,smul_apply,LinearMap.coe_toContinuousLinearMap',map_smul,
    ← mul_smul,he,viewed,relativeFour,
    show x+(X+(Y+Z))/4*z+(-(X-(Y+Z))-2*(Y-Z))/4*z=x+Z*z by ring,
    show x+(X+(Y+Z))/4*z+(-(X-(Y+Z))+2*(Y-Z))/4*z=x+Y*z by ring,
    show x+(X+(Y+Z))/4*z+(X-(Y+Z))/4*z=x+X/2*z by ring]

theorem fFour_eq (A B z : ℂ) : fFour t v A B z =
    cm L H 4 (relativeFour t v A B z) 0 := by
  rw [fFour,fourVec_center,show A/2-((-A+2*B)/4+(-A-2*B)/4) = A by ring,
    show (-A+2*B)/4-(-A-2*B)/4 = B by ring,
    show (A/2+((-A+2*B)/4+(-A-2*B)/4))/4*z = 0 by ring]

theorem fourVec_inner [NeZero L] [NeZero H] (X Y Z U V W z w : ℂ) :
    ⟪fourVec t v X Y Z z,fourVec t v U V W w⟫_ℂ =
      Complex.exp ((conj (X+(Y+Z))*(U+(V+W))/4)*conj z*w) *
      ⟪fFour t v (X-(Y+Z)) (Y-Z) z,fFour t v (U-(V+W)) (V-W) w⟫_ℂ := by
  rw [fourVec_center,fourVec_center,fFour_eq,fFour_eq,
    (relativeFour_charged t v _ _ z).polarized (relativeFour_charged t v _ _ w)]
  congr 2
  simp only [map_div₀,map_mul,map_ofNat]
  push_cast
  ring
end

section
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Panel L H} {x y z : ℂ}
variable {v : Full L H K}
open JetSeries Radial

variable (t : Panel L H) (v : Full L H K)
open Cert (Index₂ orders u rot jointFact splitFact)

theorem fourColumn_flip {T p j k : ℕ} (h : p+j+k=T) :
    fourColumn t v T ⟨p,k⟩ = fourColumn t v T ⟨p,j⟩ := by
  simp only [fourColumn,show T-p-k=j by omega,show T-p-j=k by omega]
  congr 1
  funext x
  simp only [fourJet,triJet,uJet,LinearMap.smul_apply,map_smul]
  rw [dressed_comm t x k j,smul_comm]

def slaterColumn (d r : ℕ) :=
  ∑ i ∈ orders d, ((jointFact d i * rot d d r i.1 i.2 : ℝ):ℂ) • fourColumn t v d i

def relColumn (d r : ℕ) :=
  ((u d r / 4^d:ℝ):ℂ) • slaterColumn t v d r

theorem slaterColumn_odd {r : ℕ} (hr : Odd r) (d : ℕ) :
    slaterColumn t v d r = 0 := by
  have ht : slaterColumn t v d r = -slaterColumn t v d r := by
    unfold slaterColumn
    rw [Cert.orders_sum,← sum_neg_distrib]
    refine sum_congr rfl fun p hp => ?_
    rw [← sum_neg_distrib,← sum_range_reflect]
    refine sum_congr rfl fun j hj => ?_
    simp only [mem_range] at hp hj
    simp only [Nat.add_sub_cancel]
    have hh : p+j+(d-p-j)=d := by omega
    have hf : jointFact d ⟨p,d-p-j⟩ = jointFact d ⟨p,j⟩ := by
      simp only [jointFact,splitFact,show d-p-(d-p-j)=j by omega]
      ring
    rw [hf,Cert.rot_flip hh,hr.neg_one_pow,neg_one_mul,fourColumn_flip t v hh,
      mul_neg,Complex.ofReal_neg,neg_smul]
  have hx : (2:ℂ) • slaterColumn t v d r = 0 := by
    rw [two_smul,← neg_eq_iff_add_eq_zero,← ht]
  exact (smul_eq_zero.mp hx).resolve_left (by norm_num)

theorem relColumn_odd {r : ℕ} (hr : Odd r) (d : ℕ) : relColumn t v d r = 0 := by
  rw [relColumn,slaterColumn_odd t v hr,smul_zero]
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

theorem fFour_tay (a b : ℝ) (d : ℕ) :
    tay (fFour t v a b) d =
      ∑ r ∈ range (d+1), ((b^r*a^(d-r):ℝ):ℂ) • relColumn t v d r := by
  rw [fFour,fourVec_tay]
  simp only [relColumn,slaterColumn,smul_sum,← mul_smul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_smul]
  congr 1
  have he := congrArg Complex.ofReal (Cert.center_expansion hi a b)
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_sub,
    Complex.ofReal_ofNat,mul_assoc] at he ⊢
  exact he

theorem fFour_even (a b : ℝ) (d : ℕ) :
    tay (fFour t v a b) d =
      ∑ h ∈ range (dim d), ((b^(2*h)*a^(d-(2*h)):ℝ):ℂ) • relColumn t v d (2*h) := by
  rw [fFour_tay,even_sum d _ (fun r _ hr => by rw [relColumn_odd t v hr,smul_zero])]

def rayColumn (T : ℕ) (x y : ℝ) :=
  ∑ i ∈ orders T, ((x^i.1 * y^i.2:ℝ):ℂ) • fourColumn t v T i

theorem rayColumn_eq (T : ℕ) (x y : ℝ) :
    rayColumn t v T x y = tay (fourVec t v x y 1) T := by
  simp only [rayColumn,fourVec_tay,one_pow,mul_one,Complex.ofReal_pow,Complex.ofReal_mul]

theorem rayColumn_inner [NeZero L] [NeZero H] (T : ℕ) (x y a b : ℝ) :
    ip (rayColumn t v T x y) (rayColumn t v T a b) =
      ∑ d ∈ range (T+1), ((x+(y+1))*(a+(b+1))/4)^(T-d) / (T-d).factorial *
        ip (tay (fFour t v (x-(y+1):ℝ) (y-1:ℝ)) d)
          (tay (fFour t v (a-(b+1):ℝ) (b-1:ℝ)) d) := by
  rw [rayColumn_eq,rayColumn_eq]
  apply ip_diag (fourVec_diff t v _ _ _) (fourVec_diff t v _ _ _) (fFour_diff t v _ _)
    (fFour_diff t v _ _)
  intro z w
  rw [fourVec_inner]
  simp only [map_add,Complex.conj_ofReal,map_one]
  push_cast
  rfl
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
open EvenCert (triples form4 rotation)

def relGram (d h g : ℕ) :=
  weight * ip (relColumn t v d (2*h)) (relColumn t v d (2*g))

def colGram (T : ℕ) (i j : Index₂) :=
  weight * ip (fourColumn t v T i) (fourColumn t v T j)

theorem relGram_diag (d h : ℕ) :
    relGram t v d h h = weight * ‖relColumn t v d (2*h)‖^2 := by rw [relGram,ip_self]

theorem relGram_nn (d h : ℕ) : 0 ≤ relGram t v d h h := by
  rw [relGram_diag,weight]
  positivity

theorem relGram_comm (d h g : ℕ) : relGram t v d h g = relGram t v d g h := by
  rw [relGram,relGram,ip_swap]

theorem colGram_ray (T : ℕ) (x y a b : ℝ) :
    ∑ i ∈ orders T, x^i.1*y^i.2 * (∑ j ∈ orders T, a^j.1*b^j.2*colGram t v T i j) =
      weight * ip (rayColumn t v T x y) (rayColumn t v T a b) := by
  unfold rayColumn
  rw [ip_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [ip_left,ip_sum']
  simp only [ip_right,mul_sum,colGram]
  exact sum_congr rfl fun j _ => by ring

variable [NeZero L] [NeZero H]

theorem relGram_ray (T : ℕ) (x y a b : ℝ) :
    weight * ip (rayColumn t v T x y) (rayColumn t v T a b) =
    ∑ l ∈ triples T, form4 T l.1 l.2.1 x y * form4 T l.1 l.2.2 a b *
      (Cert.centerMass T l.1 * relGram t v l.1 l.2.1 l.2.2) := by
  rw [rayColumn_inner,EvenCert.triples_sum,mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [fFour_even,fFour_even,ip_sum,mul_sum,mul_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [ip_left,ip_sum']
  simp only [ip_right,mul_sum]
  refine sum_congr rfl fun g _ => ?_
  rw [EvenCert.form4_product,relGram]
  ring

theorem fourGram {T : ℕ} {i j : Index₂} (hi : i ∈ orders T) (hj : j ∈ orders T) :
    colGram t v T i j = ∑ l ∈ triples T, rotation T l.1 l.2.1 i * rotation T l.1 l.2.2 j *
      (Cert.centerMass T l.1 * relGram t v l.1 l.2.1 l.2.2) :=
  EvenCert.mixed_unique (l := colGram t v T)
    (f := fun l => Cert.centerMass T l.1 * relGram t v l.1 l.2.1 l.2.2)
    (fun x y a b => (colGram_ray t v T x y a b).trans (relGram_ray t v T x y a b)) hi hj
end

end FCI.Bose.Canonical.Arc
