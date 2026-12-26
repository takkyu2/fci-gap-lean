module

public import FCI.PhysicalRows

/-!
# Mixed coefficients by integration on two unit circles
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Hol

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem circle_swap {f : ℂ → ℂ → E} (hc : Continuous (Function.uncurry f)) :
    circleAverage (fun z => circleAverage (f z) 0 1) 0 1 =
      circleAverage (fun w => circleAverage (fun z => f z w) 0 1) 0 1 := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 (2*π))
  let g := fun x y => f (circleMap 0 1 x) (circleMap 0 1 y)
  have hg : Continuous (Function.uncurry g) :=
    hc.comp (((continuous_circleMap ..).comp continuous_fst).prodMk
      ((continuous_circleMap ..).comp continuous_snd))
  have hi : Integrable (Function.uncurry g) (μ.prod μ) := by
    unfold μ
    rw [Measure.prod_restrict]
    exact (hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  simp only [circleAverage_def,intervalIntegral.integral_of_le (by positivity : 0 ≤ 2*π),
    integral_smul]
  exact congrArg (fun w : E => (2*π)⁻¹ • (2*π)⁻¹ • w) (integral_integral_swap (f := g) hi)

theorem pick_one {F : ℂ → E} (hf : Differentiable ℂ F) (n : ℕ) :
    circleAverage (fun z => conj z^n • F z) 0 1 = tay F n := by
  simpa using pick hf zero_lt_one n

theorem swap {f : ℂ → ℂ → E} (hc : Continuous (Function.uncurry f))
    (hz : ∀ w, Differentiable ℂ (fun z => f z w))
    (hw : ∀ z, Differentiable ℂ (f z)) (n m : ℕ)
    (hu : Differentiable ℂ (fun z => tay (f z) m))
    (hv : Differentiable ℂ (fun w => tay (fun z => f z w) n)) :
    tay (fun z => tay (f z) m) n = tay (fun w => tay (fun z => f z w) n) m := by
  let g (z w : ℂ) := conj z^n • conj w^m • f z w
  have ht : Continuous (Function.uncurry g) :=
    ((continuous_star.comp continuous_fst).pow n).smul
      (((continuous_star.comp continuous_snd).pow m).smul hc)
  have he (z : ℂ) : circleAverage (g z) 0 1 = conj z^n • tay (f z) m := by
    unfold g
    rw [circleAverage_fun_smul,pick_one (hw z)]
  have hf (w : ℂ) : circleAverage (fun z => g z w) 0 1 = conj w^m • tay (fun z => f z w) n := by
    unfold g
    simp_rw [smul_comm _ (conj w^m)]
    rw [circleAverage_fun_smul,pick_one (hz w)]
  have hh := circle_swap ht
  simpa only [he,hf,pick_one hu,pick_one hv] using hh

theorem tay_linear {F : ℂ → E} (hf : Differentiable ℂ F) (n : ℕ) :
    tay (fun z => z • F z) (n+1) = tay F n := by
  have h (i : ℕ) (x : ℂ) : iteratedDeriv i (fun z => z • F z) x =
      x • iteratedDeriv i F x + (i:ℂ) • iteratedDeriv (i-1) F x := by
    induction i generalizing x with
    | zero => simp
    | succ i ih =>
      rw [iteratedDeriv_succ,funext ih]
      have hh := ((hasDerivAt_id' x).smul (JetSeries.diff hf i x).hasDerivAt).add
        ((JetSeries.diff hf (i-1) x).hasDerivAt.const_smul (i:ℂ))
      refine hh.deriv.trans ?_
      rw [Nat.add_sub_cancel,iteratedDeriv_succ]
      cases i with
      | zero => simp
      | succ i =>
        simp only [Nat.add_sub_cancel,← iteratedDeriv_succ,Nat.cast_succ,one_smul,add_smul]
        abel
  rw [tay,h,tay,zero_smul,zero_add,Nat.add_sub_cancel,Nat.factorial_succ,
    Nat.cast_mul,← mul_smul]
  congr 1
  field_simp

end FCI.Hol
