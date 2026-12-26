module

public import FCI.Bose.Arc.Three

/-!
# Control of the sampled densities and their moments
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

theorem short_sample :
    ∃ m₀ : ℕ, ∀ L H : ℕ, ∀ [NeZero L] [NeZero H], m₀ ≤ L → m₀ ≤ H →
      ∀ t : Panel L H, ∀ x : ℂ, Short (probe L H t x) := by
  obtain ⟨r,hr⟩ := eventually_atTop.mp ((vanishing 0 0).eventually_lt_const
    (show (0:ℝ) < 1/100 by norm_num))
  refine ⟨r,fun L H _ _ hl hh t x => ?_⟩
  obtain ⟨a,ha,he⟩ := (window L H t).expansion
  rw [Short,← pristine_diag,he,gram_diag]
  trans ∑ i, ‖basis L H t x i‖^2
  · exact sum_le_sum fun i _ => mul_le_of_le_one_left (sq_nonneg _) (ha i).2
  rw [← pristine_diag]
  have h := (Complex.re_le_norm _).trans (base_bound hl hh t x x)
  simp only [carrier_self,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_div,
    exp_zero,mul_one,Complex.sub_re,Complex.one_re] at h
  linarith only [h,hr r le_rfl]

def Sampled (L H : ℕ) (t : Panel L H) := ∀ x : ℂ, Short (probe L H t x)

theorem row_occupation {t : Panel L H} (hs : Sampled L H t) (hn : n < K) (hv : Below n v) (x : ℂ) :
    ‖row L H K t x v‖^2 ≤ 21/20 * ‖v‖^2 + 2 * mass t v x := by
  rw [mass,removed,hitAt,pair_hit]
  exact occupation (hs x) ((hv.mode _).free hn)

theorem row_pair_bound {t : Panel L H} (hs : Sampled L H t) (hn : n < K) (hv : Below n v) (x y : ℂ) :
    ‖row L H K t x (row L H K t y v)‖^2 ≤
      11/5 * ‖v‖^2 + 31/10 * (mass t v x + mass t v y) := by
  simp only [mass,removed,hitAt,pair_hit]
  exact den_pair (hs x) (hs y) hn hv
end

section
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Panel L H} {x y z u : ℂ}
variable {v : Full L H K}
open JetSeries Radial

variable (t : Panel L H) (v : Full L H K)

def quadDen (x u s : ℂ) :=
  ‖row L H K t (x+large u) (row L H K t (x+large s) (removed t v x))‖^2

def quadMean (u s : ℂ) := weight * ∫ x in dom L H, quadDen t v x u s

def dblDen (x u : ℂ) := mass t (removed t v x) (x+large u)
def dblMean (u : ℂ) := weight * ∫ x in dom L H, dblDen t v x u

def fourth := ∫ u, countWeight u * ∫ s, countWeight s * quadMean t v u s
def counted := ∫ u, countWeight u * dblMean t v u

def near := ∫ u, nearWeight u * dblMean t v u

theorem quadDen_cont : Continuous (fun p : (ℂ × ℂ) × ℂ => quadDen t v p.2 p.1.1 p.1.2) := by
  simp only [quadDen,row,mode,LinearMap.sum_apply,LinearMap.smul_apply]
  fun_prop

theorem quadMean_cont : Continuous (Function.uncurry (quadMean t v)) := by
  have h := continuous_parametric_integral_of_continuous (μ := volume)
    (f := fun (p : ℂ × ℂ) x => quadDen t v x p.1 p.2) (quadDen_cont t v) (compact_dom L H)
  exact (continuous_const (y := weight)).mul h

theorem dblDen_eq (x u : ℂ) : dblDen t v x u = quadDen t v x u u / 2 := by
  rw [dblDen,mass,removed,hitAt,pair_hit]
  rfl

theorem dblDen_cont : Continuous (Function.uncurry (dblDen t v)) := by
  change Continuous (fun p : ℂ × ℂ => dblDen t v p.1 p.2)
  simp only [dblDen_eq]
  exact ((quadDen_cont t v).comp ((continuous_snd.prodMk continuous_snd).prodMk
    continuous_fst)).div_const _

theorem dblMean_eq (u : ℂ) : dblMean t v u = quadMean t v u u / 2 := by
  simp only [dblMean,quadMean,dblDen_eq,integral_div]
  ring

theorem dblMean_cont : Continuous (dblMean t v) := by
  simp only [funext (dblMean_eq t v)]
  exact ((quadMean_cont t v).comp (continuous_id.prodMk continuous_id)).div_const _

theorem quadMean_nn (u s : ℂ) : 0 ≤ quadMean t v u s :=
  mul_nonneg weight_pos.le (integral_nonneg fun _ => sq_nonneg _)

theorem dblMean_nn (u : ℂ) : 0 ≤ dblMean t v u :=
  mul_nonneg weight_pos.le (integral_nonneg fun _ => sq_nonneg _)

theorem dbl_int (u : ℂ) : IntegrableOn (fun x => dblDen t v x u) (dom L H) :=
  ((dblDen_cont t v).comp (continuous_id.prodMk (continuous_const (y := u)))).continuousOn.integrableOn_compact
    (compact_dom ..)

theorem quad_int (u s : ℂ) : IntegrableOn (fun x => quadDen t v x u s) (dom L H) :=
  ((quadDen_cont t v).comp ((continuous_const (y := (u,s))).prodMk continuous_id)).continuousOn.integrableOn_compact
    (compact_dom ..)

theorem quadMean_bound [NeZero L] [NeZero H] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u s, quadMean t v u s ≤ C := by
  obtain ⟨M,hM,h⟩ := row_bound t K
  refine ⟨M^4 * contact t v, mul_nonneg (by positivity) (contact_nn ..), fun u s => ?_⟩
  rw [quadMean,contact,mul_left_comm (M^4)]
  apply mul_le_mul_of_nonneg_left _ weight_pos.le
  rw [← integral_const_mul]
  apply integral_mono (quad_int t v u s) ((mass_int t v).const_mul _)
  intro x
  have hh := (h (x+large u) _).trans (mul_le_mul_of_nonneg_left
    (h (x+large s) (removed t v x)) hM)
  refine (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans_eq ?_
  simp only [mass]
  ring
end

section
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Panel L H} {x y z u : ℂ}
variable {v : Full L H K}
open JetSeries Radial

theorem triMean_upper {t : Panel L H} (hs : Sampled L H t) (hn : n < K) (hv : Below n v)
    (u : ℂ) : triMean t v u ≤ 21/20 * contact t v + 2 * dblMean t v u := by
  have h : (∫ x in dom L H, triDensity t v x u) ≤
      ∫ x in dom L H, 21/20 * mass t v x + 2 * dblDen t v x u :=
    integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
      (((mass_int t v).const_mul _).add ((dbl_int t v u).const_mul _))
      (Eventually.of_forall fun x => row_occupation hs hn (hv.hit _) (x+large u))
  rw [integral_add ((mass_int t v).const_mul _) ((dbl_int t v u).const_mul _),
    integral_const_mul,integral_const_mul] at h
  rw [triMean,contact,dblMean]
  refine (mul_le_mul_of_nonneg_left h weight_pos.le).trans_eq ?_
  unfold mass
  ring

theorem quadMean_upper {t : Panel L H} (hs : Sampled L H t) (hn : n < K) (hv : Below n v)
    (u s : ℂ) : quadMean t v u s ≤
      11/5 * contact t v + 31/10 * (dblMean t v u + dblMean t v s) := by
  have h : (∫ x in dom L H, quadDen t v x u s) ≤
      ∫ x in dom L H, 11/5 * mass t v x + 31/10 * (dblDen t v x u + dblDen t v x s) :=
    integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
      (((mass_int t v).const_mul _).add (((dbl_int t v u).add (dbl_int t v s)).const_mul _))
      (Eventually.of_forall fun x => row_pair_bound hs hn (hv.hit _) (x+large u) (x+large s))
  rw [integral_add (g := fun x => 31/10 * (dblDen t v x u + dblDen t v x s))
    ((mass_int t v).const_mul _)
    (((dbl_int t v u).add (dbl_int t v s)).const_mul _),integral_const_mul,integral_const_mul,
    integral_add (dbl_int t v u) (dbl_int t v s)] at h
  rw [quadMean,contact,dblMean,dblMean]
  refine (mul_le_mul_of_nonneg_left h weight_pos.le).trans_eq ?_
  unfold mass
  ring

theorem near_pos (u : ℂ) : 0 < nearWeight u :=
  mul_pos (mul_pos (by norm_num) weight_pos) (bell_pos ..)

theorem near_int : Integrable nearWeight :=
  (bell_int (by norm_num)).const_mul _

theorem countWeight_le (u : ℂ) : countWeight u ≤ 11/20 * nearWeight u := by
  rw [countWeight,nearWeight,← mul_assoc,← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) weight_pos.le)
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)))
    (bell_pos ..).le (by have := weight_pos; positivity)

variable (t : Panel L H) (v : Full L H K)

theorem near_nn : 0 ≤ near t v :=
  integral_nonneg (fun u => mul_nonneg (near_pos u).le (dblMean_nn ..))

variable [NeZero L] [NeZero H]

theorem dbl_weight {f : ℂ → ℝ} (hf : Integrable f) (hp : ∀ u, 0 ≤ f u) :
    Integrable (fun u => f u * dblMean t v u) := by
  obtain ⟨C,hC,h⟩ := quadMean_bound t v
  refine (hf.mul_const (C/2)).mono' (hf.aestronglyMeasurable.mul
    (dblMean_cont t v).aestronglyMeasurable) (Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hp u) (dblMean_nn ..)),dblMean_eq]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (h u u) (by norm_num)) (hp u)

theorem counted_upper : counted t v ≤ 11/20 * near t v := by
  rw [counted,near,← integral_const_mul]
  apply integral_mono (dbl_weight t v count_int (fun u => (count_pos u).le))
    ((dbl_weight t v near_int (fun u => (near_pos u).le)).const_mul _)
  intro u
  dsimp only
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (countWeight_le u) (dblMean_nn ..)

theorem take_count {f : ℂ → ℝ} {a b : ℝ} (hf : ∀ u, 0 ≤ f u)
    (h : ∀ u, f u ≤ a + b * dblMean t v u) :
    (∫ u, countWeight u * f u) ≤ 20 * a + b * counted t v := by
  have hi := count_int.mul_const a
  have hj := (dbl_weight t v count_int (fun u => (count_pos u).le)).const_mul b
  rw [counted,← count_total,← integral_mul_const,← integral_const_mul,← integral_add hi hj]
  apply integral_mono_of_nonneg (Eventually.of_forall fun u => mul_nonneg (count_pos u).le (hf u))
    (hi.add hj)
  exact Eventually.of_forall fun u =>
    (mul_le_mul_of_nonneg_left (h u) (count_pos u).le).trans_eq (by simp only [Pi.add_apply]; ring)
end

end FCI.Bose.Canonical.Arc
