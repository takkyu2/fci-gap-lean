module

public import FCI.Bose.Arc.Contact

/-!
# Integrated packet estimates for the mixed sampling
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

variable [NeZero L] [NeZero H] (t : Panel L H) (v : Full L H K)

theorem product_mean (u : ℂ) :
    ∫ x in Frame.tile (2*L) H 0, ‖removed t v x‖ * ‖removed t v (x+u)‖ ≤ ∫ x in Frame.tile (2*L) H 0, mass t v x := by
  have hi := mass_int t v
  unfold dom at hi
  have hj : IntegrableOn (fun x => mass t v (x+u)) (Frame.tile (2*L) H 0) :=
    ((mass_cont t v).comp (continuous_id.add_const u)).continuousOn.integrableOn_compact
      (compact_tile ..)
  have hk : IntegrableOn (fun x => ‖removed t v x‖ * ‖removed t v (x+u)‖) (Frame.tile (2*L) H 0) :=
    ((removed_cont t v).norm.mul ((removed_cont t v).norm.comp (continuous_id.add_const u))).continuousOn.integrableOn_compact
      (compact_tile ..)
  have h := integral_mono (hk.const_mul 2) (hi.add hj) (fun x => by
    dsimp only [Pi.add_apply]
    rw [mass,mass]
    nlinarith only [sq_nonneg (‖removed t v x‖-‖removed t v (x+u)‖)])
  simp only [Pi.add_apply] at h
  rw [integral_const_mul,integral_add hi hj,tile_shift (2*L) H (mass_move t v) u] at h
  linarith only [h]

structure Dominated (t : Panel L H) (v : Full L H K) (F : ℂ → ℂ → ℂ) (C b : ℝ) : Prop where
  cont : Continuous (Function.uncurry F)
  nn : 0 ≤ C
  pos : 0 < b
  bound : ∀ x y, ‖F x y‖ ≤ C * bell b (y-x) * (‖removed t v x‖ * ‖removed t v y‖)

namespace Dominated
variable {t : Panel L H} {v : Full L H K} {F : ℂ → ℂ → ℂ} {C b : ℝ}

theorem plane_bound (h : Dominated t v F C b) :
    ∃ M, ∀ x y, ‖F x y‖ ≤ M * bell b (y-x) := by
  obtain ⟨M,hM,hb⟩ := bound_removed t v
  refine ⟨C*(M*M),fun x y => (h.bound x y).trans ?_⟩
  rw [mul_right_comm C]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul (hb x) (hb y) (norm_nonneg _) hM) h.nn) (bell_pos ..).le

theorem row_int (h : Dominated t v F C b) (x : ℂ) : Integrable (F x) := by
  obtain ⟨M,hM⟩ := h.plane_bound
  exact (((bell_int h.pos).comp_sub_right x).const_mul M).mono'
    (h.cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall (hM x))

theorem uncurry_int (h : Dominated t v F C b) :
    Integrable (fun p : ℂ × ℂ => F p.1 (p.1+p.2)) ((Box.area (2*L) H).prod volume) := by
  obtain ⟨M,hM⟩ := h.plane_bound
  exact joint_int (h.cont.comp (continuous_fst.prodMk (continuous_fst.add continuous_snd)))
    (M := M) (bell_int h.pos) fun x u => by simpa only [add_sub_cancel_left] using! hM x (x+u)

theorem mixed_int (h : Dominated t v F C b) :
    IntegrableOn (fun x => ∫ y, F x y) (Frame.tile (2*L) H 0) := by
  have he (x : ℂ) : ∫ u, F x (x+u) = ∫ y, F x y := integral_add_left_eq_self _ _
  simpa only [he,Box.area,IntegrableOn] using h.uncurry_int.integral_prod_left

theorem at_offset (h : Dominated t v F C b) (u : ℂ) :
    ‖∫ x in Frame.tile (2*L) H 0, F x (x+u)‖ ≤ C * bell b u * ∫ x in Frame.tile (2*L) H 0, mass t v x := by
  have hi : Continuous (fun x => F x (x+u)) :=
    h.cont.comp (continuous_id.prodMk (continuous_id.add_const u))
  have hj : Continuous (fun x => C * bell b u * (‖removed t v x‖ * ‖removed t v (x+u)‖)) :=
    continuous_const.mul ((removed_cont t v).norm.mul ((removed_cont t v).norm.comp (continuous_id.add_const u)))
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono (hi.norm.continuousOn.integrableOn_compact (compact_tile (2*L) H 0))
      (hj.continuousOn.integrableOn_compact (compact_tile (2*L) H 0)) ?_).trans ?_)
  · intro x
    simpa only [add_sub_cancel_left] using h.bound x (x+u)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (product_mean t v u) (mul_nonneg h.nn (bell_pos ..).le)

theorem total (h : Dominated t v F C b) :
    ‖∫ x in Frame.tile (2*L) H 0, ∫ y, F x y‖ ≤ C * (π/b) * ∫ x in Frame.tile (2*L) H 0, mass t v x := by
  have he (x : ℂ) : ∫ y, F x y = ∫ u, F x (x+u) := (integral_add_left_eq_self _ _).symm
  simp_rw [he]
  rw [integral_integral_swap (f := fun x u => F x (x+u)) h.uncurry_int]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono h.uncurry_int.integral_prod_right.norm
      (((bell_int h.pos).const_mul C).mul_const _) h.at_offset).trans_eq ?_)
  rw [integral_mul_const,integral_const_mul,bell_total h.pos]

end Dominated
end

section
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Panel L H} {x y z u : ℂ}
variable {v : Full L H K}
open JetSeries Radial

variable (t : Panel L H) (v : Full L H K)

def direct (t : Panel L H) (v : Full L H K) (x y : ℂ) :=
  carrier (small x) (small y)^2 * ⟪removed t v x,removed t v y⟫_ℂ

theorem direct_cont : Continuous (Function.uncurry (direct t v)) :=
  ((carrier_cont.comp ((small_cont.comp continuous_fst).prodMk
    (small_cont.comp continuous_snd))).pow 2).mul (((removed_cont t v).comp continuous_fst).inner
      ((removed_cont t v).comp continuous_snd))

theorem direct_norm (x y : ℂ) : ‖direct t v x y‖ ≤
    bell (1/2) (y-x) * (‖removed t v x‖ * ‖removed t v y‖) := by
  rw [direct,norm_mul,norm_pow,carrier_norm,← exp_nat_mul,bell,← small_sub,norm_small]
  push_cast
  rw [show 2*(-(‖y-x‖^2/2)/2) = -(1/2)*‖y-x‖^2 by ring]
  exact mul_le_mul_of_nonneg_left (norm_inner_le_norm ..) (exp_pos _).le

def analytic (t : Panel L H) (v : Full L H K) (x u : ℂ) :=
  (envelopeAt (small x):ℂ)^2 * Complex.exp (-2*conj (small x)*small u) *
    ⟪removed t v x,bx L H K t (small x+small u) v⟫_ℂ

theorem analytic_diff (x : ℂ) : Differentiable ℂ (analytic t v x) := by
  have hh : Differentiable ℂ (fun u => bx L H K t (small x+small u) v) :=
    (bx_diff t v).comp (by unfold small; fun_prop :
      Differentiable ℂ (fun u => small x+small u))
  exact (show Differentiable ℂ (fun u => (envelopeAt (small x):ℂ)^2 *
    Complex.exp (-2*conj (small x)*small u)) by unfold small; fun_prop).mul
      ((innerSL ℂ (removed t v x)).differentiable.comp hh)

theorem analytic_zero (x : ℂ) : analytic t v x 0 = (mass t v x:ℂ) := by
  have he : ⟪removed t v x,removed t v x⟫_ℂ = (‖removed t v x‖:ℂ)^2 :=
    inner_self_eq_norm_sq_to_K ..
  rw [mass,Complex.ofReal_pow,← he,analytic,show small 0 = 0 by simp [small],add_zero,
    mul_zero,Complex.exp_zero,mul_one]
  conv_rhs => rhs; rw [removed_eq]
  rw [inner_smul_right]

theorem direct_translate (x u : ℂ) :
    direct t v x (x+u) = bell 1 u • analytic t v x u := by
  rw [direct]
  conv_lhs => rhs; rhs; rw [removed_eq]
  rw [small_add,inner_smul_right,← mul_assoc,carrier_translate,
    analytic,Complex.real_smul,show bell 2 (small u) = bell 1 u by
      rw [bell,bell,norm_small]; congr 1; ring]
  ring

variable [NeZero L] [NeZero H]
theorem direct_int (x : ℂ) : Integrable (direct t v x) := by
  obtain ⟨M,hM,hb⟩ := bound_removed t v
  refine (((bell_int (show (0:ℝ) < 1/2 by norm_num)).comp_sub_right x).mul_const (M*M)).mono'
    ((direct_cont t v).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable ?_
  filter_upwards with y
  exact (direct_norm t v x y).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (hb x) (hb y) (norm_nonneg _) hM) (bell_pos ..).le)

theorem reproduce (x : ℂ) :
    ∫ y, direct t v x y = (π:ℂ) * mass t v x := by
  have hi := (direct_int t v x).comp_add_left x
  rw [← integral_add_left_eq_self _ x]
  simp_rw [direct_translate] at hi ⊢
  rw [Radial.mean (by norm_num) (analytic_diff t v x) hi,analytic_zero,Complex.real_smul,div_one]
end

section
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Panel L H} {x y z u : ℂ}
variable {v : Full L H K}
open JetSeries Radial

variable (t : Panel L H) (v : Full L H K)

theorem move_kernel (x y : ℂ) (j : Site) :
    pristine (basis L H t) (x,y+periods (2*L) H j) =
      conj (windPhase L H t j (small y)) * pristine (basis L H t) (x,y) := by
  simp only [pristine,kernel,basis_move,Pi.smul_apply,smul_eq_mul,map_mul,mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm ..

def first (t : Panel L H) (v : Full L H K) (x y : ℂ) :=
  carrier (small x) (small y) * pristine (basis L H t) (x,y) *
    ⟪removed t v x,removed t v y⟫_ℂ

theorem first_cont : Continuous (Function.uncurry (first t v)) :=
  ((carrier_cont.comp ((small_cont.comp continuous_fst).prodMk
    (small_cont.comp continuous_snd))).mul (pristine_cont (basis_cont L H t))).mul
      (((removed_cont t v).comp continuous_fst).inner ((removed_cont t v).comp continuous_snd))

theorem first_factor (x y : ℂ) (j : Site) :
    first t v x (y+periods (2*L) H j) = weightImage L H t (small x) (small y) j *
      (pristine (basis L H t) (x,y) * ⟪removed t v x,removed t v y⟫_ℂ) := by
  have hw : conj (windPhase L H t j (small y)) * windPhase L H t j (small y) = 1 := by
    rw [Complex.conj_mul',wind_norm]; norm_num
  rw [first,move_kernel,removed_move,inner_smul_right,weight_lift,small_add,
    show small (periods (2*L) H j) = wind L H j by rfl]
  linear_combination carrier (small x) (small y+wind L H j) *
    pristine (basis L H t) (x,y) * windPhase L H t j (small y) *
    ⟪removed t v x,removed t v y⟫_ℂ * hw

variable [NeZero L] [NeZero H]

theorem pristine_sum (x y : ℂ) :
    HasSum (weightImage L H t (small x) (small y)) (pristine (basis L H t) (x,y)) := by
  rw [pristine_eq]
  simpa only [coeff_base,pow_zero,mul_one] using
    overlap_series L H t (small x) (small y) 0 0

theorem first_sum (x y : ℂ) :
    HasSum (fun j => first t v x (y+periods (2*L) H j))
      (overlap (basis L H t) (removed t v) (x,y)) := by
  have h := (pristine_sum (L := L) (H := H) t x y).mul_right
    (pristine (basis L H t) (x,y) * ⟪removed t v x,removed t v y⟫_ℂ)
  rw [overlap,sq,mul_assoc]
  exact h.congr_fun (first_factor t v x y)

def remainder (t : Panel L H) (v : Full L H K) (x y : ℂ) := first t v x y - direct t v x y

theorem remainder_bound (hl : m ≤ L) (hh : m ≤ H) :
    Dominated t v (remainder t v) (windingError (m/2) 0 0) (1/8) := by
  refine ⟨(first_cont t v).sub (direct_cont t v),windingError_nn ..,by norm_num,fun x y => ?_⟩
  rw [remainder,first,direct,sq,← sub_mul,← mul_sub,norm_mul,norm_mul,
    carrier_norm,← small_sub,norm_small]
  refine mul_le_mul ?_ (norm_inner_le_norm ..) (norm_nonneg _)
    (mul_nonneg (windingError_nn ..) (bell_pos ..).le)
  refine (mul_le_mul_of_nonneg_left (base_bound hl hh t x y) (exp_pos _).le).trans_eq ?_
  rw [mul_left_comm,← exp_add,bell]
  congr 2
  ring
end

section
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Panel L H} {x y z u : ℂ}
variable {v : Full L H K}
open JetSeries Radial

variable (t : Panel L H) (v : Full L H K)

def singlePlane (t : Panel L H) (v : Full L H K) (x y : ℂ) :=
  2 * carrier (small x) (small y) *
    ⟪row L H K t y (removed t v x),row L H K t x (removed t v y)⟫_ℂ

theorem row_move (L H K : ℕ) (t : Panel L H) (y : ℂ) (j : Site) :
    row L H K t (y+periods (2*L) H j) = windPhase L H t j (small y) • row L H K t y := by
  rw [row,probe_move,mode_scale,row]

theorem singlePlane_factor (x y : ℂ) (j : Site) :
    singlePlane t v x (y+periods (2*L) H j) = weightImage L H t (small x) (small y) j *
      (2 * ⟪row L H K t y (removed t v x),row L H K t x (removed t v y)⟫_ℂ) := by
  have hw : conj (windPhase L H t j (small y)) * windPhase L H t j (small y) = 1 := by
    rw [Complex.conj_mul',wind_norm]; norm_num
  rw [singlePlane,row_move,LinearMap.smul_apply,removed_move,map_smul,inner_smul_left,
    inner_smul_right,weight_lift,small_add,show small (periods (2*L) H j) = wind L H j by rfl]
  linear_combination 2 * carrier (small x) (small y+wind L H j) * windPhase L H t j (small y) *
    ⟪row L H K t y (removed t v x),row L H K t x (removed t v y)⟫_ℂ * hw

variable [NeZero L] [NeZero H]

theorem row_bound (K : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℂ, ∀ w : Full L H K, ‖row L H K t x w‖ ≤ M*‖w‖ := by
  let F (x : ℂ) := LinearMap.toContinuousLinearMap (row L H K t x)
  have hc : Continuous F := by
    simp only [F,row,mode,map_sum,map_smul]
    fun_prop
  have hp (x : ℂ) (j : Site) : ‖F (x+periods (2*L) H j)‖ = ‖F x‖ := by
    rw [show F (x+periods (2*L) H j) = windPhase L H t j (small x) • F x by
      unfold F; rw [row_move,map_smul],norm_smul,wind_norm,one_mul]
  obtain ⟨M,hM,h⟩ := periodic_bound (2*L) H hc.norm hp
  exact ⟨M,hM,fun x w => ((F x).le_opNorm w).trans (mul_le_mul_of_nonneg_right
    (h x) (norm_nonneg _))⟩

theorem single_dom : ∃ C, Dominated t v (singlePlane t v) C (1/4) := by
  obtain ⟨M,hM,h⟩ := row_bound t K
  refine ⟨2*(M*M),?_,by positivity,by norm_num,fun x y => ?_⟩
  · have hc : Continuous (fun p : ℂ × ℂ => carrier (small p.1) (small p.2)) :=
      carrier_cont.comp ((small_cont.comp continuous_fst).prodMk (small_cont.comp continuous_snd))
    unfold Function.uncurry singlePlane row
    fun_prop
  rw [singlePlane,norm_mul,norm_mul,Complex.norm_ofNat,carrier_norm,← small_sub,norm_small,
    bell,show -(‖y-x‖^2/2)/2 = -(1/4)*‖y-x‖^2 by ring]
  refine (mul_le_mul_of_nonneg_left ((norm_inner_le_norm ..).trans
    (mul_le_mul (h y _) (h x _) (norm_nonneg _) (by positivity))) (by positivity)).trans_eq ?_
  ring

theorem single_sum (x y : ℂ) :
    HasSum (fun j => singlePlane t v x (y+periods (2*L) H j))
      (exchange (basis L H t) (probe L H t) (removed t v) (x,y)) := by
  have h := (pristine_sum (L := L) (H := H) t x y).mul_right
    (2 * ⟪row L H K t y (removed t v x),row L H K t x (removed t v y)⟫_ℂ)
  rw [exchange,mul_comm (2:ℂ),mul_assoc]
  exact h.congr_fun (singlePlane_factor t v x y)
end

section
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Panel L H} {x y z u : ℂ}
variable {v : Full L H K}
open JetSeries Radial

variable [NeZero L] [NeZero H] (t : Panel L H) (v : Full L H K)

theorem unfold_pair (x : ℂ) :
    ∫ y in dom L H, overlap (basis L H t) (removed t v) (x,y) =
      (∫ y, remainder t v x y) + (π:ℂ) * mass t v x := by
  have hi := (remainder_bound t v (Nat.zero_le L) (Nat.zero_le H)).row_int x
  have he : ∀ y, remainder t v x y + direct t v x y = first t v x y := fun y => sub_add_cancel ..
  have hi' : Integrable (first t v x) :=
    (hi.add (direct_int t v x)).congr (Eventually.of_forall he)
  rw [dom,fold_plane (2*L) H hi' (first_sum t v x),← reproduce t v x,
    ← integral_add hi (direct_int t v x)]
  simp only [he]

theorem pairCost_formula :
    pairCost t v = contact t v + weight^2 *
      (∫ x in dom L H, ∫ y, remainder t v x y).re := by
  have hi := (remainder_bound t v (Nat.zero_le L) (Nat.zero_le H)).mixed_int
  have hj : IntegrableOn (fun x => (π:ℂ) * (mass t v x:ℂ)) (dom L H) :=
    (mass_int t v).ofReal.const_mul _
  rw [pairCost,bracket,setIntegral_prod _ ((overlap_cont (basis_cont L H t)
    (removed_cont t v)).continuousOn.integrableOn_compact ((compact_dom L H).prod (compact_dom L H)))]
  simp_rw [unfold_pair]
  erw [integral_add hi hj,integral_const_mul,integral_complex_ofReal,Complex.add_re,
    Complex.re_ofReal_mul,Complex.ofReal_re]
  simp only [Complex.ofReal_re]
  unfold contact weight mass dom
  field_simp
  ring

theorem pairCost_error (hl : m ≤ L) (hh : m ≤ H) :
    |pairCost t v - contact t v| ≤ 8 * windingError (m/2) 0 0 * contact t v := by
  rw [pairCost_formula,add_sub_cancel_left,abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _ |>.trans
    (remainder_bound t v hl hh).total) (sq_nonneg _)).trans_eq (by
      unfold contact weight mass dom
      field_simp)

theorem pairCost_lower :
    ∃ m₀ : ℕ, ∀ L H : ℕ, ∀ [NeZero L] [NeZero H], m₀ ≤ L → m₀ ≤ H →
      ∀ K : ℕ, ∀ t : Panel L H, ∀ v : Full L H K, 999/1000 * contact t v ≤ pairCost t v := by
  obtain ⟨m₀,h₀⟩ := eventually_atTop.mp ((vanishing 0 0).eventually_lt_const
    (show (0:ℝ) < 1/8000 by norm_num))
  refine ⟨m₀,fun L H _ _ hl hh K t v => ?_⟩
  have h := (abs_le.mp (pairCost_error t v hl hh)).1
  linarith only [h,mul_le_mul_of_nonneg_right (h₀ m₀ le_rfl).le (contact_nn t v)]
end

section
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Panel L H} {x y z u : ℂ}
variable {v : Full L H K}
open JetSeries Radial

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ → E}

theorem integral_large (f : ℂ → E) :
    ∫ z, f z = (2:ℝ) • ∫ u, f (large u) := by
  simp only [large,scaleArg,← Complex.real_smul]
  rw [Measure.integral_comp_smul,Complex.finrank_real_complex,Real.sq_sqrt (by norm_num),
    abs_of_pos (by norm_num : 0 < (2:ℝ)⁻¹),smul_smul,mul_inv_cancel₀ (by norm_num),one_smul]

omit [NormedSpace ℝ E] in
theorem integrable_large (hf : Integrable f) : Integrable (fun z => f (large z)) := by
  simp only [large,scaleArg,← Complex.real_smul]
  exact hf.comp_smul (by positivity)

end

variable [NeZero L] [NeZero H] (t : Panel L H) (v : Full L H K)

def averagedSingle (t : Panel L H) (v : Full L H K) (u : ℂ) :=
  ∫ x in dom L H, singlePlane t v x (x+large u)

theorem averagedSingle_int : Integrable (averagedSingle t v) := by
  obtain ⟨_,h⟩ := single_dom t v
  exact integrable_large (f := fun u => ∫ x in dom L H, singlePlane t v x (x+u))
    h.uncurry_int.integral_prod_right

theorem singleCost_plane :
    singleCost t v = 2 * weight^2 * (∫ u, averagedSingle t v u).re := by
  obtain ⟨_,hd⟩ := single_dom t v
  rw [singleCost,bracket,setIntegral_prod _ ((exchange_cont (basis_cont L H t)
    (probe_cont L H t) (removed_cont t v)).continuousOn.integrableOn_compact
    ((compact_dom L H).prod (compact_dom L H)))]
  have h (x : ℂ) :
      ∫ y in dom L H, exchange (basis L H t) (probe L H t) (removed t v) (x,y) =
      ∫ u, singlePlane t v x (x+u) := by
    rw [dom,fold_plane (2*L) H (hd.row_int x) (single_sum t v x),integral_add_left_eq_self]
  simp_rw [h]
  rw [integral_integral_swap (f := fun x u => singlePlane t v x (x+u))
    (show Integrable _ ((volume.restrict (dom L H)).prod volume) from hd.uncurry_int)]
  rw [integral_large (fun u => ∫ x in dom L H, singlePlane t v x (x+u)),
    Complex.real_smul,Complex.re_ofReal_mul]
  unfold averagedSingle
  ring
end

end FCI.Bose.Canonical.Arc
