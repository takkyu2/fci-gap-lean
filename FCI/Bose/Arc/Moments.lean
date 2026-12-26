module

public import FCI.Bose.Arc.Upper

/-!
# Two relative coordinates and Gaussian quadrature for four-body amplitudes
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

def shape (a b : ℂ) := fFour t v a b 1

def form (a b : ℂ) := viewed 4 (relativeFour t v a b 1) 0

theorem shape_pack (a b : ℂ) : shape t v a b = pack L H (form t v a b) := fFour_eq ..

theorem shape_ray (a b z : ℂ) : shape t v (a*z) (b*z) = fFour t v a b z := by
  rw [shape,fFour_eq,fFour_eq]
  have h : relativeFour t v (a*z) (b*z) 1 = relativeFour t v a b z := by
    funext x
    simp only [relativeFour,mul_one]
    ring_nf
  rw [h]

theorem form_cont {X : Type*} [TopologicalSpace X] {a b f : X → ℂ}
    (ha : Continuous a) (hb : Continuous b) (hf : Continuous f) :
    Continuous (fun x => form t v (a x) (b x) (f x)) := by
  simp only [form,viewed_origin,relativeFour]
  refine ((Complex.continuous_ofReal.comp (env_cont.comp hf)).pow 4).smul ?_
  exact cx_cont t (by fun_prop) (cx_cont t (by fun_prop)
    ((bx_diff t v).continuous.comp (by fun_prop)))

theorem form_diff {a b : ℂ → ℂ} (ha : Differentiable ℂ a) (hb : Differentiable ℂ b) (x : ℂ) :
    Differentiable ℂ (fun z => form t v (a z) (b z) x) := by
  simp only [form,viewed_origin,relativeFour]
  exact (cx_dyn t (by fun_prop) (cx_dyn t (by fun_prop)
    ((bx_diff t v).comp (by fun_prop)))).const_smul ((envelopeAt x:ℂ)^4)

theorem shape_cont : Continuous (Function.uncurry (shape t v)) := by
  change Continuous (fun p : ℂ × ℂ => shape t v p.1 p.2)
  simp only [shape_pack]
  exact pack_cont L H (f := fun p : ℂ × ℂ => form t v p.1 p.2)
    (form_cont t v (continuous_fst.comp continuous_fst)
      (continuous_snd.comp continuous_fst) continuous_snd)

theorem shape_diff {a b : ℂ → ℂ} (ha : Differentiable ℂ a) (hb : Differentiable ℂ b) :
    Differentiable ℂ (fun z => shape t v (a z) (b z)) := by
  simp only [shape_pack]
  exact pack_diff L H (f := fun z => form t v (a z) (b z))
    (form_cont t v (ha.continuous.comp continuous_fst)
      (hb.continuous.comp continuous_fst) continuous_snd) (form_diff t v ha hb)

theorem fFour_joint : Continuous (Function.uncurry (fFour t v 1)) := by
  change Continuous (fun p : ℂ × ℂ => fFour t v 1 p.1 p.2)
  simp_rw [← shape_ray]
  exact (shape_cont t v).comp (f := fun p : ℂ × ℂ => (1*p.2,p.1*p.2))
    ((continuous_const.mul continuous_snd).prodMk
    (continuous_fst.mul continuous_snd))

theorem fFour_b_diff (z : ℂ) : Differentiable ℂ (fun b => fFour t v 1 b z) := by
  simp_rw [← shape_ray]
  exact shape_diff t v (differentiable_const _) (differentiable_id.mul_const _)
end

section
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Panel L H} {x y z u : ℂ}
variable {v : Full L H K}
open JetSeries Radial

variable (t : Panel L H) (v : Full L H K)

theorem ray_norm (x u s : ℂ) :
    ‖fourRay t v 0 s u 1 (small x)‖^2 =
      exp (‖s‖^2 + ‖u‖^2) * quadDen t v x u s := by
  simp only [fourRay,singleField,smul_apply,LinearMap.coe_toContinuousLinearMap',
    triRay,tri,zero_div,mul_one,add_zero,quadDen,removed_eq,row_eq,
    small_add,small_large,LinearMap.smul_apply,map_smul]
  simp only [norm_smul,norm_mul,norm_pow,mul_pow _ _ 2,amplitude_sq,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (env_pos _),
    add_zero,norm_zero,zero_pow (by decide : 2 ≠ 0),exp_zero,exp_add]
  ring

theorem fourRay_centre (u s : ℂ) :
    Continuous (fourRay t v 0 s u 1) :=
  (fourRay_cont t v 0 s u).comp (continuous_const.prodMk continuous_id)

theorem quadMean_ray (u s : ℂ) :
    weight * ‖fourVec t v 0 s u 1‖^2 = exp (‖s‖^2+‖u‖^2) * quadMean t v u s := by
  rw [fourVec,pack_norm L H (fourRay_centre ..)]
  simp only [ray_norm,integral_const_mul,quadMean,mul_left_comm weight]

theorem ray_center_norm [NeZero L] [NeZero H] (u s : ℂ) :
    ‖fourVec t v 0 s u 1‖^2 =
      exp (‖s+u‖^2/4) * ‖shape t v (-(s+u)) (s-u)‖^2 := by
  have h := fourVec_inner t v 0 s u 0 s u 1 1
  have eq (a : Cloud L H K) : ⟪a,a⟫_ℂ = ((‖a‖^2:ℝ):ℂ) := by
    rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]; rfl
  rw [eq,eq,zero_add,Complex.conj_mul',map_one,mul_one,mul_one,zero_sub] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_div,Complex.ofReal_ofNat]
  simpa only [Complex.ofReal_pow,shape] using h

theorem relative_sq (u s : ℂ) :
    ‖s+u‖^2 + ‖s-u‖^2 = 2*(‖s‖^2+‖u‖^2) := by
  simp only [Complex.sq_norm,Complex.normSq_add,Complex.normSq_sub]
  ring

theorem quadMean_relative [NeZero L] [NeZero H] (u s : ℂ) :
    quadMean t v u s = weight * bell (1/4) (-(s+u)) *
      (bell (1/2) (s-u) * ‖shape t v (-(s+u)) (s-u)‖^2) := by
  have h := quadMean_ray t v u s
  rw [ray_center_norm] at h
  apply mul_left_cancel₀ (exp_pos (‖s‖^2+‖u‖^2)).ne'
  rw [← h,bell,bell,norm_neg,show ‖s+u‖^2/4 =
    ‖s‖^2+‖u‖^2 + (-(1/4)*‖s+u‖^2 + -(1/2)*‖s-u‖^2) by linarith [relative_sq u s],
    exp_add,exp_add,exp_add]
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
open EvenCert (dim)

theorem facing_poly_diff (d : ℕ) :
    Differentiable ℂ (fun b => tay (fFour t v 1 b) d) := by
  simp only [fFour,fourVec_tay]
  fun_prop

theorem facing_poly (d : ℕ) :
    (fun b => tay (fFour t v 1 b) d) =
      fun b => ∑ r ∈ range (d+1), b^r • relColumn t v d r := by
  have hd : Differentiable ℂ (fun b : ℂ => ∑ r ∈ range (d+1), b^r • relColumn t v d r) := by
    fun_prop
  refine (Complex.analyticOnNhd_univ_iff_differentiable.mpr
    (facing_poly_diff t v d)).eq_of_frequently_eq
      (Complex.analyticOnNhd_univ_iff_differentiable.mpr hd)
      ((punctured Complex.continuous_ofReal Complex.ofReal_injective 0).frequently
        (Frequently.of_forall fun b => ?_))
  simpa only [Complex.ofReal_one,one_pow,mul_one,Complex.ofReal_pow] using fFour_tay t v 1 b d

def slice (r : ℕ) (a : ℂ) := tay (shape t v a) r

theorem along_first (b : ℂ) : Differentiable ℂ (fun a => shape t v a b) :=
  shape_diff t v differentiable_id (differentiable_const b)

theorem along_second (a : ℂ) : Differentiable ℂ (shape t v a) :=
  shape_diff t v (differentiable_const a) differentiable_id

theorem slice_diff (r : ℕ) : Differentiable ℂ (slice t v r) :=
  coeff_diff (shape_cont t v) (along_first t v) (along_second t v) r

theorem slice_eq (r : ℕ) (z : ℂ) :
    tay (fun b => fFour t v 1 b z) r = z^r • slice t v r z := by
  simp only [← shape_ray,mul_comm _ z,mul_one]
  exact tay_scale (along_second t v z) z r

theorem mixed_column (j r : ℕ) :
    relColumn t v (j+r) r = tay (slice t v r) j := by
  have hv : Differentiable ℂ (fun z => tay (fun b => fFour t v 1 b z) r) := by
    simp only [slice_eq]
    exact (differentiable_id.pow r).smul (slice_diff t v r)
  have he := Hol.swap (fFour_joint t v) (fFour_b_diff t v) (fFour_diff t v 1) r (j+r)
    (facing_poly_diff t v (j+r)) hv
  rw [facing_poly,funext (slice_eq t v r),tay_shift_degree (slice_diff t v r),
    tay_sum_fin (f := fun k b => b^k • relColumn t v (j+r) k)
      (fun i _ => by fun_prop)] at he
  simpa only [tay_vec_pow,sum_ite_eq,mem_range,ite_eq_left (by omega : r < j+r+1)] using he
end

section
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Panel L H} {x y z u : ℂ}
variable {v : Full L H K}
open JetSeries Radial

variable (t : Panel L H) (v : Full L H K)


def whole (a b : ℝ) (x : ℂ) := bell a x * ∫ y, gauss b (shape t v x) y

variable {a b : ℝ}

theorem inner_sum (a : ℝ) (hb : 0 < b)
    (hi : ∀ x, Integrable (gauss b (shape t v x))) (N : ℕ) (x : ℂ) :
    ∑ r ∈ range N, bicoeff b r * gauss a (slice t v r) x ≤ whole t v a b x := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (gauss_lower (along_second t v x) hb (hi x) N) (bell_pos a x).le)
  rw [mul_sum]
  refine le_of_eq (sum_congr rfl fun r _ => ?_)
  unfold gauss Hol.mass bicoeff slice
  ring

theorem slice_int (hb : 0 < b) (hi : ∀ x, Integrable (gauss b (shape t v x)))
    (ho : Integrable (whole t v a b)) (r : ℕ) : Integrable (gauss a (slice t v r)) := by
  have h := bic_pos hb r
  refine (ho.div_const (bicoeff b r)).mono'
    (gauss_cont (slice_diff t v r).continuous _).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  have he (j : ℕ) : 0 ≤ gauss a (slice t v j) x := mul_nonneg (bell_pos ..).le (sq_nonneg _)
  rw [Real.norm_eq_abs,abs_of_nonneg (he r),le_div_iff₀ h,mul_comm]
  exact le_trans (single_le_sum (f := fun j => bicoeff b j * gauss a (slice t v j) x)
    (fun j _ => mul_nonneg (bic_pos hb j).le (he j)) (mem_range.mpr (Nat.lt_succ_self r)))
      (inner_sum t v a hb hi (r+1) x)

def pricedMode (a b : ℝ) (r j : ℕ) :=
  bicoeff b r * (π/a * Hol.mass a (slice t v r) j)

theorem two_gauss (ha : 0 < a) (hb : 0 < b) (hi : ∀ x, Integrable (gauss b (shape t v x)))
    (ho : Integrable (whole t v a b)) (N : ℕ) :
    ∑ r ∈ range N, ∑ j ∈ range N, pricedMode t v a b r j ≤ ∫ x, whole t v a b x := by
  let f := fun r x => bicoeff b r * gauss a (slice t v r) x
  have hh (r : ℕ) (_ : r ∈ range N) : Integrable (f r) :=
    (slice_int t v hb hi ho r).const_mul _
  refine le_trans ?_ (integral_mono (integrable_finsetSum _ hh) ho (inner_sum t v a hb hi N))
  rw [integral_finsetSum _ hh]
  refine sum_le_sum fun r _ => ?_
  simp only [pricedMode,f,integral_const_mul]
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left
    (gauss_lower (slice_diff t v r) ha (slice_int t v hb hi ho r) N) (bic_pos hb r).le
end

section
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Panel L H} {x y z u : ℂ}
variable {v : Full L H K}
open JetSeries Radial

def kernel4 (t : Panel L H) (v : Full L H K) (a b : ℂ) :=
  bell (21/76) a * gauss (10/19) (shape t v a) b

variable (t : Panel L H) (v : Full L H K)

theorem kernel4_cont : Continuous (Function.uncurry (kernel4 t v)) :=
  ((bell_cont _).comp continuous_fst).mul
    (((bell_cont _).comp continuous_snd).mul ((shape_cont t v).norm.pow 2))

theorem kernel4_nn (a b : ℂ) : 0 ≤ kernel4 t v a b :=
  mul_nonneg (bell_pos ..).le (mul_nonneg (bell_pos ..).le (sq_nonneg _))

variable [NeZero L] [NeZero H]

theorem bell_kernel4 (s u : ℂ) :
    bell (1/38) (-(s+u)) * bell (1/38) (s-u) * quadMean t v u s =
      weight * kernel4 t v (-(s+u)) (s-u) := by
  rw [quadMean_relative,kernel4,gauss,show (21/76:ℝ) = 1/38 + 1/4 by norm_num,
    show (10/19:ℝ) = 1/38 + 1/2 by norm_num]
  simp only [bell,neg_add,add_mul,exp_add]
  ring

theorem kernel4_bound : ∃ C : ℝ, ∀ a b,
    ‖kernel4 t v a b‖ ≤ bell (1/38) a * bell (1/38) b * C := by
  obtain ⟨C,hC,h⟩ := quadMean_bound t v
  refine ⟨C/weight,fun a b => ?_⟩
  have hh := bell_kernel4 t v ((-a+b)/2) ((-a-b)/2)
  rw [show -((-a+b)/2+(-a-b)/2) = a by ring,show (-a+b)/2-(-a-b)/2=b by ring] at hh
  rw [Real.norm_eq_abs,abs_of_nonneg (kernel4_nn ..),← mul_div_assoc,le_div_iff₀ weight_pos,
    mul_comm _ weight,← hh]
  exact mul_le_mul_of_nonneg_left (h _ _) (mul_nonneg (bell_pos ..).le (bell_pos ..).le)
end

section
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Panel L H} {x y z u : ℂ}
variable {v : Full L H K}
open JetSeries Radial

variable (t : Panel L H) (v : Full L H K)

variable [NeZero L] [NeZero H]

theorem kernel4_row (a : ℂ) : Integrable (gauss (10/19) (shape t v a)) := by
  obtain ⟨C,h⟩ := kernel4_bound t v
  refine ((((bell_int (show (0:ℝ)<1/38 by norm_num)).const_mul (bell (1/38) a)).mul_const C).div_const
    (bell (21/76) a)).mono' (gauss_cont (along_second t v a).continuous _).aestronglyMeasurable
      (Eventually.of_forall fun b => ?_)
  rw [le_div_iff₀ (bell_pos ..),mul_comm]
  have hh := h a b
  rw [kernel4,norm_mul,Real.norm_eq_abs,abs_of_pos (bell_pos ..)] at hh
  exact hh

theorem kernel4_outer : Integrable (whole t v (21/76) (10/19)) := by
  obtain ⟨C,h⟩ := kernel4_bound t v
  have hi := bell_int (show (0:ℝ)<1/38 by norm_num)
  have hj : Integrable (Function.uncurry (kernel4 t v)) (volume.prod volume) :=
    ((hi.mul_prod hi).mul_const C).mono' (kernel4_cont t v).aestronglyMeasurable
      (Eventually.of_forall (fun p => h p.1 p.2))
  simpa only [Function.uncurry_apply_pair,kernel4,integral_const_mul,whole] using!
    hj.integral_prod_left

theorem kernel4_shear : Integrable
    (Function.uncurry (fun u a => kernel4 t v a (-a-2*u))) (volume.prod volume) := by
  obtain ⟨C,h⟩ := kernel4_bound t v
  have hi := bell_int (show (0:ℝ)<1/76 by norm_num)
  have hc : Continuous (Function.uncurry (fun u a => kernel4 t v a (-a-2*u))) :=
    (kernel4_cont t v).comp (f := fun p : ℂ × ℂ => (p.2,-p.2-2*p.1)) (by fun_prop)
  refine ((hi.mul_prod hi).mul_const |C|).mono' hc.aestronglyMeasurable
    (Eventually.of_forall (fun p => ?_))
  obtain ⟨u,a⟩ := p
  refine (h a (-a-2*u)).trans ((mul_le_mul_of_nonneg_left (le_abs_self C)
    (mul_nonneg (bell_pos ..).le (bell_pos ..).le)).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)))
  simp only [bell,← exp_add,exp_le_exp]
  have he := norm_add_le a (-a-2*u)
  rw [show a+(-a-2*u) = -(2*u) by ring,norm_neg,norm_mul,Complex.norm_ofNat] at he
  nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ 2*‖u‖) he 2,
    sq_nonneg (‖a‖-‖-a-2*u‖)]


theorem fourth_integral :
    fourth t v = prefactor * ∫ a, whole t v (21/76) (10/19) a := by
  have he (u s : ℂ) : countWeight u * (countWeight s * quadMean t v u s) =
      ((20/19*weight)^2 * weight) * kernel4 t v (-(s+u)) (s-u) := by
    have h : bell (1/19) u * bell (1/19) s =
        bell (1/38) (-(s+u)) * bell (1/38) (s-u) := by
      simp only [bell,norm_neg,← exp_add]
      congr 1
      linarith [relative_sq u s]
    rw [countWeight,countWeight, mul_assoc ((20/19*weight)^2) weight,← bell_kernel4]
    linear_combination (20/19*weight)^2 * quadMean t v u s * h
  rw [fourth]
  conv_lhs => arg 2; ext u; rw [← integral_const_mul]; simp only [he]
  simp only [integral_const_mul]
  rw [rotate (f := kernel4 t v) (kernel4_shear t v)]
  simp only [kernel4,whole,prefactor,integral_const_mul]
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
open EvenCert (dim)

def fourMass (d h : ℕ) := 4^d / u d (2*h) * relGram t v d h h
def fourTrace (T : ℕ) := ∑ d ∈ range (T+1), ∑ h ∈ range (dim d), fourMass t v d h

theorem fourMass_nn (d h : ℕ) : 0 ≤ fourMass t v d h :=
  mul_nonneg (div_nonneg (by positivity) (Cert.u_pos ..).le) (relGram_nn ..)

theorem price_eq (j h : ℕ) :
    prefactor * pricedMode t v (21/76) (10/19) (2*h) j =
    EvenCert.w₄ (j+2*h) (2*h) * fourMass t v (j+2*h) h := by
  rw [fourMass,relGram_diag,mixed_column]
  unfold prefactor pricedMode bicoeff Hol.mass EvenCert.w₄ EvenCert.t Cert.u splitFact
  rw [Nat.add_sub_cancel,pow_add (4:ℝ)]
  have hx : (4:ℝ)^j = ((21/76)^j)⁻¹ / ((19/20)/(2-19/20))^j := by
    rw [← inv_pow,← div_pow]
    norm_num
  have hy : (4:ℝ)^(2*h) = (2^(2*h) * ((10/19)^(2*h))⁻¹) / (19/20)^(2*h) := by
    rw [← inv_pow,← mul_pow,← div_pow]
    norm_num
  rw [hx,hy,div_div_eq_mul_div]
  have hu := pi_pos.ne'
  unfold weight
  field_simp
  ring

theorem fourth_lower [NeZero L] [NeZero H] (N : ℕ) :
    ∑ d ∈ range N, ∑ h ∈ range (dim d), EvenCert.w₄ d (2*h) * fourMass t v d h ≤
      fourth t v := by
  rw [fourth_integral]
  have he := two_gauss t v (by norm_num) (by norm_num) (kernel4_row t v) (kernel4_outer t v) N
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he prefactor_pos.le)
  rw [mul_sum]
  simp_rw [mul_sum]
  have hf (r j : ℕ) : 0 ≤ prefactor * pricedMode t v (21/76) (10/19) r j :=
    mul_nonneg prefactor_pos.le (mul_nonneg (bic_pos (by norm_num) r).le
      (mul_nonneg (by positivity) (Hol.mass_nn (by norm_num) _ _)))
  refine le_trans ?_ (even_triangle N _ hf)
  exact le_of_eq (sum_congr rfl fun d _ => sum_congr rfl fun h hh => by
    rw [price_eq,Nat.sub_add_cancel (by simp only [mem_range,dim] at hh; omega : 2*h ≤ d)])

theorem trace_upper [NeZero L] [NeZero H] :
    1/40000 * fourTrace t v 17 ≤ EvenCert.quadCost * fourth t v := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (fourth_lower t v (17+1)) EvenCert.price_four.1)
  simp only [fourTrace,mul_sum]
  refine sum_le_sum fun d hd => sum_le_sum fun h hh => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (EvenCert.quad_trace
    (Nat.le_of_lt_succ (mem_range.mp hd)) (by simp only [mem_range,dim] at hh; omega))
    (fourMass_nn ..)
end

end FCI.Bose.Canonical.Arc
