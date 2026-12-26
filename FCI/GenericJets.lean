module

public import FCI.Upper

/-!
# A common displacement for finitely many interpolation problems

An entire family of rectangular maps admitting one injective value
has full column rank throughout a punctured neighbourhood of zero.
Only one finite determinant is required per problem.
-/

@[expose] public section
noncomputable section
open Finset Module Filter Topology
namespace FCI.Box

theorem entire_product {ι : Type*} (s : Finset ι) (f : ℂ → ι → ℂ)
    (hf : ∀ i, Differentiable ℂ (fun z => f z i)) :
    Differentiable ℂ (fun z => ∏ i ∈ s, f z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s h ih =>
    simp only [prod_insert h]
    exact (hf x).mul ih

theorem full_near {V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W]
    [NormedSpace ℂ V] [NormedSpace ℂ W] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    {A : ℂ → V →ₗ[ℂ] W} (hf : ∀ v, Differentiable ℂ (fun z => A z v))
    {u : ℂ} (hu : Function.Injective (A u)) :
    ∀ᶠ z in 𝓝[≠] (0:ℂ), Function.Injective (A z) := by
  classical
  obtain ⟨B,hB⟩ := (A u).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hu)
  let V₀ := Module.finBasis ℂ V
  let C (z : ℂ) := B.comp (A z)
  let d (z : ℂ) := LinearMap.det (C z)
  have hd : Differentiable ℂ d := by
    have h (i j) : Differentiable ℂ (fun z => LinearMap.toMatrix V₀ V₀ (C z) i j) := by
      simp only [LinearMap.toMatrix_apply,← Basis.coord_apply]
      exact (LinearMap.toContinuousLinearMap ((V₀.coord i).comp B)).differentiable.comp (hf (V₀ j))
    simp only [d,← LinearMap.det_toMatrix V₀,Matrix.det_apply']
    apply Differentiable.fun_sum
    intro σ _
    apply Differentiable.const_mul
    exact entire_product _ _ (fun i => h (σ i) i)
  have hne : ∀ᶠ z in 𝓝[≠] (0:ℂ), d z ≠ 0 := by
    rcases (hd.analyticAt 0).eventually_eq_zero_or_eventually_ne_zero with e|e
    · have h₁ : AnalyticOnNhd ℂ d Set.univ := fun x _ => hd.analyticAt x
      have h₂ : AnalyticOnNhd ℂ (fun _ : ℂ => (0:ℂ)) Set.univ := fun _ _ => analyticAt_const
      have hh := congrFun (h₁.eq_of_eventuallyEq h₂ (z₀ := 0) e) u
      rw [show d u = 1 by unfold d C; rw [hB,LinearMap.det_id]] at hh
      exact (one_ne_zero hh).elim
    · exact e
  filter_upwards [hne] with z hz
  have hi : Function.Injective (C z) :=
    LinearMap.ker_eq_bot.mp ((LinearMap.isUnit_iff_ker_eq_bot _).mp
      ((LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hz)))
  exact fun _ _ h => hi (congrArg B h)

end FCI.Box
