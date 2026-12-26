module

public import FCI.OrbitChange

/-!
# Continuity of filtered observables and skew generators
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Flow
open Cooling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {A B H K U : Obs E} {s t : ℝ}

open Filtering Real
variable {Δ : ℝ} (b : Window Δ)

omit [FiniteDimensional ℂ E] in
theorem average_change {X Y : ℝ → Obs E} {C : ℝ}
    (hx : Integrable (fun t => b.w t • X t))
    (hy : Integrable (fun t => b.w t • Y t))
    (he : ∀ t, ‖X t - Y t‖ ≤ C*(1+|t|)*exp (b.κ*√|t|)) :
    ‖average b X - average b Y‖ ≤ C*b.mass := by
  rw [average,average,← integral_sub hx hy]
  simp only [← smul_sub]
  exact average_bound b (X := fun t => X t - Y t) he

theorem filtered_change (h : star H = H) (k : star K = K) (A : Obs E) :
    ‖filtered b H A - filtered b K A‖ ≤ 2*‖A‖*b.mass*‖H-K‖ := by
  rw [show 2*‖A‖*b.mass*‖H-K‖ = 2*‖H-K‖*‖A‖*b.mass by ring]
  refine average_change b (orbit_int b h A) (orbit_int b k A) fun t =>
    (orbit_change h k A t).trans ?_
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
    (by positivity)).trans (le_mul_of_one_le_right (by positivity)
      (one_le_exp_iff.mpr (mul_nonneg b.pos.le (sqrt_nonneg _))))

theorem transport_change (h : star H = H) (k : star K = K) (A : Obs E) :
    ‖transport b H A - transport b K A‖ ≤ 2*‖A‖*(2/b.κ)^2*b.mass*‖H-K‖ := by
  rw [transport,transport,← smul_sub,norm_smul,Complex.norm_I,one_mul,
    show 2*‖A‖*(2/b.κ)^2*b.mass*‖H-K‖ = 2*‖H-K‖*‖A‖*(2/b.κ)^2*b.mass by ring]
  refine average_change b (primitive_int b h A) (primitive_int b k A) fun t =>
    (primitive_change h k A t).trans ?_
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
    (by positivity)) (weight_time b t) (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem transport_cont {F : ℝ → Obs E} (hc : Continuous F) (h : ∀ s, star (F s) = F s)
    (A : Obs E) : Continuous (fun s => transport b (F s) A) := by
  refine continuous_iff_continuousAt.mpr fun s => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have ht : Tendsto (fun t => ‖F t - F s‖) (𝓝 s) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hc.continuousAt
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun t => transport_change b (h t) (h s) A)
    (by simpa only [mul_zero] using ht.const_mul (2*‖A‖*(2/b.κ)^2*b.mass))

end FCI.Flow
