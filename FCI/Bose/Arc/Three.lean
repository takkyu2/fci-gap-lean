module

public import FCI.Bose.Arc.Integral

/-!
# Three-particle amplitudes and Gaussian moments on a panel
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical.Arc

abbrev Cloud (L H K : ℕ) := Box.IntegralSpace (2*L) H (Full L H K)

section
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Panel L H} {x y z u : ℂ}
variable {v : Full L H K}
open JetSeries Radial

theorem cx_cont {X : Type*} [TopologicalSpace X] (t : Panel L H) {f : X → ℂ} {w : X → Full L H K}
    (hf : Continuous f) (hw : Continuous w) :
    Continuous (fun x => cx L H K t (f x) (w x)) :=
  ((cx_diff L H K t).continuous.comp hf).clm_apply hw

variable (t : Panel L H) (v : Full L H K)

def tri (s a x : ℂ) := (shiftAmp x s ^ 2 * shiftAmp x a) •
  cx L H K t (x+a) (bx L H K t (x+s) v)
def triVec (s a : ℂ) := pack L H (tri t v s a)

theorem tri_cont (s a : ℂ) : Continuous (tri t v s a) := by
  have hs : Continuous (fun x => shiftAmp x s ^ 2 * shiftAmp x a) := by
    unfold shiftAmp
    fun_prop
  exact hs.smul (cx_cont t (continuous_id.add_const a)
    ((bx_diff t v).continuous.comp (continuous_id.add_const s)))

def relativeThree (u x : ℂ) :=
  cx L H K t (x+(-2*u/3)) (bx L H K t (x+u/3) v)

def fThree (u : ℂ) := cm L H 3 (relativeThree t v u) 0

theorem relativeThree_charged (u : ℂ) : Charged L H t 3 (relativeThree t v u) := by
  constructor
  · exact cx_dyn t (differentiable_id.add_const _)
      ((bx_diff t v).comp (differentiable_id.add_const _))
  intro x j
  have he : mult t L H j (x+(-2*u/3)) * mult t L H j (x+u/3)^2 =
      mult t L H j x ^ 3 := by
    rw [twist_add,twist_add t L H j x (u/3),mul_pow,← Complex.exp_nat_mul]
    generalize mult t L H j x = c
    have hh : Complex.exp (conj (wind L H j)*(-2*u/3)) *
        Complex.exp ((2:ℕ)*(conj (wind L H j)*(u/3))) = 1 := by
      rw [← Complex.exp_add]
      push_cast
      ring_nf
      exact Complex.exp_zero
    linear_combination c^3 * hh
  rw [relativeThree,relativeThree,add_right_comm x (wind L H j),
    add_right_comm x (wind L H j) (u/3),cx_turn,bx_turn,
    LinearMap.smul_apply,map_smul,← mul_smul,he]

theorem relativeThree_center (s a : ℂ) :
    triVec t v s a = cm L H 3 (relativeThree t v (s-a)) ((2*s+a)/3) := by
  have he (x : ℂ) : shiftAmp x s ^ 2 * shiftAmp x a = shiftAmp x ((2*s+a)/3) ^ 3 := by
    simp only [shiftAmp,← Complex.exp_nat_mul,← Complex.exp_add]
    congr 1
    push_cast
    ring
  unfold triVec cm
  congr 1
  funext x
  rw [tri,viewed,relativeThree,he,show x+(2*s+a)/3+(-2*(s-a)/3) = x+a by ring,
    show x+(2*s+a)/3+(s-a)/3 = x+s by ring]

theorem fThree_eq (u : ℂ) : fThree t v u = triVec t v (u/3) (-2*u/3) := by
  rw [relativeThree_center,show u/3- -2*u/3 = u by ring,
    show (2*(u/3)+ -2*u/3)/3 = 0 by ring,fThree]

theorem fThree_diff : Differentiable ℂ (fThree t v) := by
  apply pack_diff L H (f := fun u => viewed 3 (relativeThree t v u) 0)
  · change Continuous (fun p : ℂ × ℂ => viewed 3 (relativeThree t v p.1) 0 p.2)
    simp only [viewed_origin,relativeThree]
    exact ((Complex.continuous_ofReal.comp (env_cont.comp continuous_snd)).pow 3).smul
      (cx_cont t (by fun_prop) ((bx_diff t v).continuous.comp (by fun_prop)))
  intro x
  simp only [viewed_origin,relativeThree]
  exact (cx_dyn t (f := fun u => x+(-2*u/3)) (by fun_prop)
    ((bx_diff t v).comp (f := fun u => x+u/3) (by fun_prop))).const_smul ((envelopeAt x:ℂ)^3)

theorem triVec_inner [NeZero L] [NeZero H] (s a r b : ℂ) :
    ⟪triVec t v s a,triVec t v r b⟫_ℂ =
      Complex.exp ((2*conj s+conj a)*(2*r+b)/3) * ⟪fThree t v (s-a),fThree t v (r-b)⟫_ℂ := by
  rw [relativeThree_center,relativeThree_center,
    (relativeThree_charged t v (s-a)).polarized (relativeThree_charged t v (r-b))]
  unfold fThree
  congr 2
  simp only [map_div₀,map_add,map_mul,map_ofNat]
  push_cast
  ring
end

section
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Panel L H} {x y z u : ℂ}
variable {v : Full L H K}
open JetSeries Radial

variable (t : Panel L H) (v : Full L H K)

theorem bare_tri (x y : ℂ) :
    row L H K t y (removed t v x) = pairFactor (small x) (small y) •
      cx L H K t (small y) (bx L H K t (small x) v) := by
  rw [row_eq,removed_eq,LinearMap.smul_apply,map_smul,pairFactor,mul_smul]

theorem translated (x u : ℂ) :
    singlePlane t v x (x+large u) = 2 * (bell 2 u:ℂ) *
      ⟪tri t v 0 u (small x),tri t v u 0 (small x)⟫_ℂ := by
  rw [singlePlane,bare_tri,bare_tri,small_add,small_large,tri,tri,add_zero]
  simp only [inner_smul_left,inner_smul_right]
  have he := triScalar (small x) u
  unfold triFactor at he
  linear_combination 2 *
    ⟪cx L H K t (small x+u) (bx L H K t (small x) v),
      cx L H K t (small x) (bx L H K t (small x+u) v)⟫_ℂ * he

def antipode {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (F : ℂ → E) (u : ℂ) :=
  2 * (bell (4/3) u:ℂ) * ⟪F (-u),F u⟫_ℂ

variable [NeZero L] [NeZero H]

theorem exchange_relative (u : ℂ) :
    averagedSingle t v u = antipode (fThree t v) u := by
  have he : averagedSingle t v u = 2 * (bell 2 u:ℂ) *
      ⟪triVec t v 0 u,triVec t v u 0⟫_ℂ := by
    simp only [averagedSingle,translated,integral_const_mul,triVec,
      pack_inner L H (tri_cont ..) (tri_cont ..)]
  rw [he,triVec_inner,map_zero,mul_zero,zero_add,add_zero,zero_sub,sub_zero,antipode,
    ← mul_assoc, mul_assoc 2]
  congr 2
  rw [bell,bell,Complex.ofReal_exp,Complex.ofReal_exp,← Complex.exp_add,
    ← Complex.normSq_eq_norm_sq]
  congr 1
  rw [Complex.ofReal_mul,Complex.ofReal_mul,← Complex.mul_conj]
  push_cast
  ring
end

section
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Panel L H} {x y z u : ℂ}
variable {v : Full L H K}
open JetSeries Radial

variable (t : Panel L H) (v : Full L H K)

def triDensity (x u : ℂ) := ‖row L H K t (x+large u) (removed t v x)‖^2

theorem triDensity_cont : Continuous (Function.uncurry (triDensity t v)) := by
  change Continuous (fun p : ℂ × ℂ => ‖row L H K t (p.1+large p.2) (removed t v p.1)‖^2)
  simp only [row,mode,LinearMap.sum_apply,LinearMap.smul_apply]
  fun_prop

theorem tri_norm (u x : ℂ) :
    ‖tri t v 0 u (small x)‖^2 = exp (‖u‖^2) * triDensity t v x u := by
  rw [tri,triDensity,bare_tri,pairFactor,small_add,small_large,add_zero,norm_smul,
    norm_mul,norm_pow,mul_pow _ _ 2,mul_pow _ _ 2,amplitude_sq,amplitude_sq,norm_smul,norm_mul,
    norm_pow,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (env_pos _),abs_of_pos (env_pos _),norm_zero,zero_pow (by decide),exp_zero,add_zero]
  ring

variable [NeZero L] [NeZero H]

theorem density_three (u : ℂ) :
    ∫ x in dom L H, triDensity t v x u = bell (2/3) u * ‖fThree t v (-u)‖^2 := by
  have he := triVec_inner t v 0 u 0 u
  have eq (a : Cloud L H K) : ⟪a,a⟫_ℂ = ((‖a‖^2:ℝ):ℂ) := by
    rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]; rfl
  rw [eq,eq,map_zero,mul_zero,zero_add,
    zero_add,zero_sub,Complex.conj_mul',triVec] at he
  simp only [← Complex.ofReal_pow,pack_norm L H (tri_cont ..),tri_norm,integral_const_mul] at he
  have ha : exp (‖u‖^2) * (∫ x in dom L H, triDensity t v x u) =
      exp (‖u‖^2/3) * ‖fThree t v (-u)‖^2 := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_div,Complex.ofReal_ofNat,
      Complex.ofReal_pow] using he
  apply mul_left_cancel₀ (exp_pos (‖u‖^2)).ne'
  rw [ha,← mul_assoc,bell,← exp_add]
  ring_nf

theorem growth_three : ∃ C, Hol.Growth (fThree t v) C := by
  obtain ⟨M,hM,hm⟩ := row_bound t K
  refine ⟨M^2 * ∫ x in dom L H, mass t v x, mul_nonneg (sq_nonneg _)
    (integral_nonneg (fun _ => sq_nonneg _)),fun u => ?_⟩
  have h := density_three t v (-u)
  rw [neg_neg,bell,norm_neg,neg_mul,exp_neg,← div_eq_inv_mul] at h
  rw [mul_comm (exp _),← div_le_iff₀ (exp_pos _),← h,← integral_const_mul]
  apply integral_mono
    (((triDensity_cont t v).comp (continuous_id.prodMk (continuous_const (y := -u)))).continuousOn.integrableOn_compact
      (compact_dom ..)) ((mass_int t v).const_mul _)
  intro x
  simpa only [Function.comp_apply,Function.uncurry_apply_pair,id_eq,triDensity,mass,mul_pow] using
    pow_le_pow_left₀ (norm_nonneg _) (hm (x+large (-u)) (removed t v x)) 2

def threeMass (n : ℕ) := weight * Hol.mass (2/3) (fThree t v) n

omit [NeZero L] [NeZero H] in
theorem threeMass_nn (n : ℕ) : 0 ≤ threeMass t v n :=
  mul_nonneg weight_pos.le (Hol.mass_nn (by norm_num) _ _)
end

section
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Panel L H} {x y z u : ℂ}
variable {v : Full L H K}
open JetSeries Radial

variable (t : Panel L H) (v : Full L H K)

def triMean (u : ℂ) := weight * ∫ x in dom L H, triDensity t v x u
def third := ∫ u, countWeight u * triMean t v u

variable [NeZero L] [NeZero H]

theorem count_eq (u : ℂ) : countWeight u * triMean t v u =
    20/19 * weight^2 * gauss (41/57) (fThree t v) (-u) := by
  rw [triMean,density_three,countWeight,gauss,bell,bell,bell,norm_neg]
  rw [show -(41/57)*‖u‖^2 = -(1/19)*‖u‖^2 + -(2/3)*‖u‖^2 by ring,exp_add]
  ring

theorem three_int : Integrable (gauss (41/57) (fThree t v)) := by
  obtain ⟨C,hC,h⟩ := growth_three t v
  refine ((bell_int (show (0:ℝ)<1/19 by norm_num)).mul_const C).mono'
    (gauss_cont (fThree_diff t v).continuous _).aestronglyMeasurable (Eventually.of_forall fun u => ?_)
  rw [gauss,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (bell_pos ..).le (sq_nonneg _))]
  refine (mul_le_mul_of_nonneg_left (h u) (bell_pos ..).le).trans_eq ?_
  rw [← mul_assoc,bell,bell,← exp_add]
  ring_nf

theorem count_integrable : Integrable (fun u => countWeight u * triMean t v u) := by
  simp_rw [count_eq]
  exact (three_int t v).comp_neg.const_mul _

theorem third_lower (N : ℕ) : ∑ n ∈ range N, EvenCert.w₃ n * threeMass t v n ≤ third t v := by
  simp only [third,count_eq,integral_const_mul,integral_neg_eq_self]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (gauss_lower (fThree_diff t v) (by norm_num) (three_int t v) N) (by positivity))
  rw [mul_sum]
  refine le_of_eq (sum_congr rfl fun n _ => ?_)
  unfold threeMass Hol.mass weight EvenCert.w₃ EvenCert.t
  have he : ((2*(19/20))/(3-19/20):ℝ)^n / (2/3)^n = 1/(41/57)^n := by
    rw [← div_pow,one_div,← inv_pow]
    norm_num
  have := pi_pos
  rw [div_eq_div_iff (by positivity) (by positivity)] at he
  field_simp
  ring_nf at he ⊢
  rw [← he]
  ring
end

end FCI.Bose.Canonical.Arc
