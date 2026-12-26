module

public import FCI.Bose.Arc.Masks
public import FCI.Bose.Arc.Inverse

/-!
# Exponential conjugation of a coercive matrix
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical.Arc
open Box MeasureTheory Hol
open _root_.FCI.Frame
open Matrix
variable {L H : ℕ} {t : Twist} {z w : ℂ}
open Fock (Orb Hopping)
variable {r C B s δ : ℝ} [NeZero L] [NeZero H]
variable {p q : Mask L H} {A : Mono L H} {u : ℂ} {η : Twist}

theorem damp_exp {x y : ℝ} (h : |x| ≤ y) :
    |exp x - 1| ≤ y * exp y := by
  obtain ⟨ha,hb⟩ := abs_le.mp h
  have hy := (abs_nonneg _).trans h
  refine abs_le.mpr ⟨?_,?_⟩
  · linarith only [ha, Real.add_one_le_exp x,
      mul_le_mul_of_nonneg_left (Real.one_le_exp hy) hy]
  · have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (exp_pos x).le
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at hh
    linarith only [hh, mul_le_mul hb (exp_le_exp.mpr hb) (exp_pos x).le hy]

theorem sep_delta (x i k : Cell L H) : |sep i x - sep k x| ≤ sep i k := by
  have h := sep_tri k i x
  rw [sep_symm k i] at h
  exact abs_le.mpr ⟨by linarith,by linarith [sep_tri i k x]⟩

def correction (s : ℝ) (j : Index L H) (A : Mono L H) : Mono L H :=
  Matrix.of fun i k => ((exp (s * (sep i.1 j.1 - sep k.1 j.1)) - 1 : ℝ) : ℂ) * A i k

theorem Fast.correction (h : Fast r C A) (hr : 0 < r) (hc : 0 ≤ C)
    (hs : 0 ≤ s) (hb : s ≤ r/2) (j : Index L H) :
    Fast (r/2/2) (s*C*(r/2/2)⁻¹) (Arc.correction s j A) := by
  intro i k
  rw [Arc.correction,Matrix.of_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have he := damp_exp (show |s * (sep i.1 j.1 - sep k.1 j.1)| ≤ s * sep i.1 k.1 by
    rw [abs_mul,abs_of_nonneg hs]
    exact mul_le_mul_of_nonneg_left (sep_delta ..) hs)
  apply (mul_le_mul he (h i k) (norm_nonneg _)
    (mul_nonneg (mul_nonneg hs (sep_nn ..)) (exp_pos _).le)).trans
  rw [Box.decay,Box.decay]
  set d := sep i.1 k.1
  have hd : 0 ≤ d := sep_nn _ _
  calc
    _ = s*C*(d*exp (s*d + -r*d)) := by rw [exp_add]; ring
    _ ≤ s*C*(d*exp (-(r/2)*d)) := by
      gcongr
      nlinarith only [mul_le_mul_of_nonneg_right hb hd]
    _ ≤ _ := by rw [mul_assoc (s*C)]; exact mul_le_mul_of_nonneg_left
                    (pay_linear (half_pos hr) d) (mul_nonneg hs hc)

theorem weight_rate (hr : 0 < r) (hc : 0 ≤ C) :
    ∃ s, 0 < s ∧ s ≤ r/2 ∧ rowSum (r/2/2) (s*C*(r/2/2)⁻¹) ≤ 1/4 := by
  obtain ⟨d,_,_,hd,he⟩ := slack_exists (half_pos hr) hc
  let s := min d (r/2)
  refine ⟨s,lt_min hd (half_pos hr),min_le_right ..,le_trans ?_ (le_trans he ?_)⟩
  · unfold rowSum
    have h := volumeSum_pos (r/2/2)
    gcongr
    exact min_le_left d (r/2)
  · unfold tiny; norm_num

def column (s : ℝ) (j : Index L H) (A : Mono L H) : Index L H → ℂ :=
  fun i => (exp (s*sep i.1 j.1) : ℂ) * A⁻¹ i j

theorem column_eq (h : Coercive A) (s : ℝ) (j : Index L H) :
    (A + correction s j A) *ᵥ column s j A = Pi.single j 1 := by
  have hu : IsUnit A.det := (isUnit_iff_isUnit_det A).mp h.unit
  funext i
  calc
    _ = (exp (s*sep i.1 j.1) : ℂ) * (A * A⁻¹) i j := by
      rw [Matrix.mul_apply,mul_sum,mulVec,dotProduct]
      refine sum_congr rfl fun k _ => ?_
      rw [Matrix.add_apply,correction,Matrix.of_apply,column,mul_sub,exp_sub,
        Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_one]
      have hz : (exp (s*sep k.1 j.1) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (exp_pos _).ne'
      field_simp
      ring
    _ = _ := by
      rw [mul_nonsing_inv _ hu]
      rw [Matrix.one_apply,Pi.single_apply]
      split_ifs with e
      · subst i; simp [sep_self]
      · rw [mul_zero]

omit [NeZero L] [NeZero H] in
theorem perturbed_bound (h : Coercive A) {E : Mono L H} (v : Index L H → ℂ)
    (he : sqv (E *ᵥ v) ≤ (1/4:ℝ)^2 * sqv v) (hv : sqv ((A+E) *ᵥ v) = 1) :
    sqv v ≤ 16 := by
  have h₁ := ipr_bound (sqv_nn v) zero_le_one (by norm_num : (0:ℝ) ≤ 1/4)
    (show sqv v ≤ 1^2 * sqv v by simp) he
  have h₂ := ipr_sq v ((A+E) *ᵥ v)
  rw [hv,mul_one] at h₂
  change quad (A+E) v ^ 2 ≤ sqv v at h₂
  rw [quad_add] at h₂
  change |quad E v| ≤ _ at h₁
  have hh : 1/4 * sqv v ≤ quad A v + quad E v := by
    linarith only [h v,(abs_le.mp h₁).1]
  have hn := (pow_le_pow_left₀ (mul_nonneg (by norm_num) (sqv_nn v)) hh 2).trans h₂
  nlinarith only [hn,sq_nonneg (sqv v-16)]

theorem Fast.inv (h : Fast r C A) (ha : Coercive A) (hr : 0 < r) (hc : 0 ≤ C)
    (hs : 0 < s) (hb : s ≤ r/2) (hd : rowSum (r/2/2) (s*C*(r/2/2)⁻¹) ≤ 1/4) :
    Fast s 4 A⁻¹ := by
  intro i j
  let v := column s j A
  have he := (h.correction hr hc hs.le hb j).bound (half_pos (half_pos hr)) (by positivity) v
  have hw := perturbed_bound ha v (he.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (rowSum_nn (by positivity)) hd 2) (sqv_nn _))) (by
      unfold v
      rw [column_eq ha,sqv_sum,sum_eq_single j]
      · simp
      · intro k _ hn; rw [Pi.single_eq_of_ne hn]; simp
      · simp)
  have hk : ‖v i‖ ≤ 4 := by
    rw [sqv_sum] at hw
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num)]
    exact (single_le_sum (f := fun k => ‖v k‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans
      (hw.trans_eq (by norm_num))
  unfold v column at hk
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _),mul_comm] at hk
  rw [Box.decay,neg_mul,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
  exact hk

end FCI.Bose.Canonical.Arc
