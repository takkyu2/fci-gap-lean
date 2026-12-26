module

public import FCI.MapHolomorphic

/-!
# Polarizing a center-of-mass identity

One complex line is sufficient. At parameters i and -i it passes
through a prescribed pair of displacements.
-/

@[expose] public section
noncomputable section
open Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Hol

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem punctured {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {f : A → B} (hc : Continuous f) (hi : Function.Injective f) (a : A) :
    Tendsto f (𝓝[≠] a) (𝓝[≠] f a) :=
  hc.continuousWithinAt.tendsto_nhdsWithin
    (fun x hx h => hx (hi (show f x = f a from h)))

theorem mixed_deriv {f g : ℂ → E} {u v : E} {x : ℂ}
    (hf : HasDerivAt f u (conj x)) (hg : HasDerivAt g v x) :
    HasDerivAt (fun z => ⟪f (conj z),g z⟫_ℂ)
      (⟪u,g x⟫_ℂ+⟪f (conj x),v⟫_ℂ) x := by
  have hc : Continuous (conj : ℂ → ℂ) := continuous_star
  have hu := (hasDerivAt_iff_tendsto_slope.mp hf).comp (punctured hc (starRingEnd ℂ).injective x)
  have hv := hasDerivAt_iff_tendsto_slope.mp hg
  have ha : Tendsto g (𝓝[≠] x) (𝓝 (g x)) := hg.continuousAt.continuousWithinAt
  rw [hasDerivAt_iff_tendsto_slope]
  refine ((hu.inner ha).add (tendsto_const_nhds.inner hv)).congr' ?_
  filter_upwards with z
  simp only [Function.comp_apply,slope_def_module,inner_smul_left,inner_smul_right,
    map_inv₀,map_sub,starRingEnd_self_apply,inner_sub_left,inner_sub_right,smul_eq_mul]
  ring

theorem mixed_diff {f g : ℂ → E} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) :
    Differentiable ℂ (fun z => ⟪f (conj z),g z⟫_ℂ) :=
  fun z => (mixed_deriv (hf _).hasDerivAt (hg z).hasDerivAt).differentiableAt

theorem real_line {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (h : ∀ r : ℝ, f r = g r) : f = g :=
  (Complex.analyticOnNhd_univ_iff_differentiable.mpr hf).eq_of_frequently_eq
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr hg)
    ((punctured Complex.continuous_ofReal Complex.ofReal_injective 0).frequently
      (Frequently.of_forall h))

theorem polarize {f g : ℂ → E} {a b : ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (h : ∀ z, ⟪f z,g z⟫_ℂ = Complex.exp (a * conj z * z) * b) (s t : ℂ) :
    ⟪f s,g t⟫_ℂ = Complex.exp (a * conj s * t) * b := by
  let u := fun z => (s+t)/2 + ((s-t)/2 * Complex.I) * z
  have hu : Differentiable ℂ u := by unfold u; fun_prop
  have he := real_line (mixed_diff (hf.comp hu) (hg.comp hu))
    (g := fun z => Complex.exp (a * JetSeries.reflect u z * u z) * b)
    (((differentiable_const a).mul (JetSeries.reflect_diff hu) |>.mul hu).cexp.mul_const b)
    (fun r => by simp only [JetSeries.reflect,Function.comp_apply,Complex.conj_ofReal,h])
  have hs : u (conj Complex.I) = s := by
    rw [Complex.conj_I]
    unfold u
    linear_combination -(s-t)/2 * Complex.I_sq
  have ht : u Complex.I = t := by
    unfold u
    linear_combination (s-t)/2 * Complex.I_sq
  simpa only [Function.comp_apply,JetSeries.reflect,hs,ht] using congrFun he Complex.I

end FCI.Hol
