module

public import FCI.SourceTransport

/-!
# A local norm estimate for the difference between a current and its spectral filter
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Flow
open Cooling Filtering

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {A B H K U : Obs E} {s t : ℝ}

variable {Δ : ℝ} (b : Window Δ)

omit [FiniteDimensional ℂ E] in
theorem norm_tangent {X : ℝ → Obs E} {D : ℝ}
    (h : HasDerivAt X A 0) (he : ∀ t, ‖X t-X 0‖ ≤ |t| * D) : ‖A‖ ≤ D := by
  apply le_of_tendsto h.tendsto_slope.norm
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hn : t ≠ 0 := ht
  rw [slope_def_module,sub_zero,norm_smul,norm_inv,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (he t) (by positivity : 0 ≤ |t|⁻¹)).trans_eq
    (inv_mul_cancel_left₀ (abs_ne_zero.mpr hn) _)

theorem filter_tangent {X : ℝ → Obs E} {D : ℝ}
    (hd : 0 < Δ) (h : star H = H) (hx : HasDerivAt X (adjointAction K H) 0)
    (he : ∀ t, ‖adjointAction A (transport b H (X t-X 0))‖ ≤ |t| * D) :
    ‖adjointAction A (K-filtered b H K)‖ ≤ D := by
  let G := ((adjointAction A).restrictScalars ℝ).comp (sourceMap b h)
  rw [← transport_source b hd h K]
  exact norm_tangent (G.hasFDerivAt.comp_hasDerivAt _ hx) fun t => by
    simp only [Function.comp_apply,← map_sub]
    exact he t

theorem filtered_sub (h : star H = H) (A B : Obs E) :
    filtered b H (A-B) = filtered b H A - filtered b H B := by
  simp only [filtered,average,orbit,map_sub,smul_sub]
  exact integral_sub (orbit_int b h A) (orbit_int b h B)

theorem filtered_skew (h : star H = H) (ha : star A = -A) :
    star (filtered b H A) = -filtered b H A := by
  have hi := (realStar (E := E)).integral_comp_comm (orbit_int b h A)
  rw [filtered,average,← realStar_apply,← hi,← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [realStar_apply,star_smul,star_trivial,orbit_eq h,star_mul,star_star,ha,
    mul_neg,neg_mul,mul_assoc,smul_neg]

end FCI.Flow
