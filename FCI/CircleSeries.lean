module

public import FCI.Angular

/-!
# Diagonalizing the two angular pairings

The same identity gives a sum of nonnegative squares at phase 1 and the
alternating series at phase -1. Absolute convergence is proved on the
circle independently of convergence of the radial moments.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Metric Set
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Hol

variable {R : ℝ}

theorem mean_sum {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {a : ℕ → ℝ}
    (hR : 0 < R) (hc : ∀ n, Continuous (f n)) (ha : Summable a)
    (hb : ∀ n z, ‖z‖ = R → ‖f n z‖ ≤ a n)
    (hg : ∀ z, HasSum (fun n => f n z) (g z)) :
    HasSum (fun n => circleAverage (f n) 0 R) (circleAverage g 0 R) := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 (2*π))
  let h := fun n θ => f n (circleMap 0 R θ)
  have hh (n : ℕ) : Integrable (h n) μ :=
    ((hc n).comp (continuous_circleMap ..)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hd : Summable (fun n => ∫ θ, ‖h n θ‖ ∂μ) := by
    apply (ha.mul_left (μ.real Set.univ)).of_nonneg_of_le
      (fun _ => integral_nonneg fun _ => norm_nonneg _)
    intro n
    have hi : Integrable (fun _ : ℝ => a n) μ :=
      continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have he := integral_mono (hh n).norm hi
      (fun θ => hb n _ (mem_sphere_zero_iff_norm.mp (circleMap_mem_sphere _ hR.le θ)))
    simpa only [integral_const,smul_eq_mul] using he
  have he := (hasSum_integral_of_summable_integral_norm hh hd).const_smul (2*π)⁻¹
  have ht (θ : ℝ) : ∑' n, h n θ = g (circleMap 0 R θ) := (hg _).tsum_eq
  simp only [ht] at he
  simp only [circleAverage_def,intervalIntegral.integral_of_le (show (0:ℝ) ≤ 2*π by positivity)]
  exact he

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {F G : ℂ → E}

theorem pick_inner (hg : Differentiable ℂ G) (hR : 0 < R) (n : ℕ) (v : E) :
    circleAverage (fun z => conj z ^ n * ⟪v,G z⟫_ℂ) 0 R =
      (R:ℂ)^(2*n) * ⟪v,tay G n⟫_ℂ := by
  let A : E →L[ℂ] ℂ := innerSL ℂ v
  have he := pick (A.differentiable.comp hg) hR n
  rw [tay,show iteratedDeriv n (A ∘ G) 0 = A (iteratedDeriv n G 0) from iter A hg n 0,
    ← map_smul] at he
  exact he

theorem circle_series (hf : Differentiable ℂ F) (hg : Differentiable ℂ G)
    (hR : 0 < R) {c : ℂ} (hc : ‖c‖ = 1) :
    HasSum (fun n => conj c ^ n * ((R:ℂ)^(2*n) * ⟪tay F n,tay G n⟫_ℂ))
      (circleAverage (fun z => ⟪F (c*z),G z⟫_ℂ) 0 R) := by
  obtain ⟨B,hB⟩ := (isCompact_sphere (0:ℂ) R).bddAbove_image hg.continuous.norm.continuousOn
  let f := fun n : ℕ => fun z : ℂ => ⟪(c*z)^n • tay F n,G z⟫_ℂ
  have h (n : ℕ) : Continuous (f n) := by
    unfold f
    have := hg.continuous
    fun_prop
  have hb (n : ℕ) (z : ℂ) (hz : ‖z‖ = R) : ‖f n z‖ ≤ R^n * ‖tay F n‖ * B := by
    unfold f
    apply (norm_inner_le_norm ..).trans
    rw [norm_smul,norm_pow,norm_mul,hc,one_mul,hz]
    exact mul_le_mul_of_nonneg_left (hB ⟨z,mem_sphere_zero_iff_norm.mpr hz,rfl⟩) (by positivity)
  have he (z : ℂ) : HasSum (fun n => f n z) ⟪F (c*z),G z⟫_ℂ := by
    have hs : HasSum (fun n => conj ⟪G z,(c*z)^n • tay F n⟫_ℂ) (conj ⟪G z,F (c*z)⟫_ℂ) :=
      ((innerSL ℂ (G z)).hasSum (expansion hf (c*z))).map (starRingEnd ℂ).toAddMonoidHom continuous_star
    simp only [inner_conj_symm] at hs
    exact hs
  refine (mean_sum hR h ((tay_sum hf hR).mul_right B) hb he).congr_fun fun n => ?_
  have ht : f n = fun z => conj c ^ n • (conj z ^ n * ⟪tay F n,G z⟫_ℂ) := by
    funext z
    simp only [f,inner_smul_left,map_pow,map_mul,mul_pow,smul_eq_mul,mul_assoc]
  rw [ht,circleAverage_fun_smul,pick_inner hg hR,smul_eq_mul]

theorem antipodal (hf : Differentiable ℂ F) (hR : 0 < R) :
    HasSum (fun n => (-1:ℂ)^n * (R:ℂ)^(2*n) * ((‖tay F n‖^2:ℝ):ℂ))
      (circleAverage (fun z => ⟪F (-z),F z⟫_ℂ) 0 R) := by
  have he (v : E) : ⟪v,v⟫_ℂ = ((‖v‖^2:ℝ):ℂ) := by
    rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]; rfl
  simpa only [neg_one_mul,map_neg,map_one,he,mul_assoc] using
    circle_series hf hf hR (c := -1) (by simp)

end FCI.Hol
