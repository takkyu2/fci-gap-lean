module

public import FCI.SwitchGap

/-!
# Exact off-band inverse and the full projector derivative
-/

@[expose] public section
noncomputable section
open Real Finset Module MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Switch
open Cooling Level Flow Flow.Resolution Filtering


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {A B H K U : Obs E} {s t c a b M ε η δ : ℝ}
    {V W : Submodule ℂ E} {u v : E}

variable {α β ω γ ξ : ℝ} {X Y Z P Q : Obs E}

variable (w : Window (δ/2)) (g : Gap V H c ε δ)

theorem filtered_adjoint (h : star H = H) (A : Obs E) :
    star (filtered w H A) = filtered w H (star A) := by
  refine ((realStar (E := E)).integral_comp_comm (orbit_int w h A)).symm.trans ?_
  simp only [realStar_apply,star_smul,star_trivial,orbit_eq h,star_mul,star_star,mul_assoc,
    filtered,Flow.average]

theorem stable_corner (hs : Stable V A) : V.starProjection * A * V.starProjection = A*V.starProjection := by
  apply ContinuousLinearMap.ext
  intro x
  exact Submodule.starProjection_eq_self_iff.mpr (hs _ (V.starProjection_apply_mem x))

include g

theorem commute_filter (A : Obs E) : Commute V.starProjection (filtered w H A) := by
  have hi := stable_corner ((separated g).filtered_stable w g.self g.stable A)
  have hj := stable_corner ((separated g).filtered_stable w g.self g.stable (star A))
  rw [← filtered_adjoint w g.self] at hj
  have hk := congrArg star hj
  rw [star_mul,star_mul,star_star,proj_star,star_mul,star_star,proj_star,← mul_assoc,hi] at hk
  exact hk.symm

theorem transport_exact (hv : Variation H V.starProjection A X) :
    X = bracket (transport w H A) V.starProjection := by
  have hw := hv.subtract (projection_sq V) (proj_star V) g.self g.comm
    (transport_skew w g.self hv.self)
  rw [action,transport_comm w (half_pos g.positive) g.self] at hw
  have ht := g.variation hw
  rw [leak,mul_assoc, (commute_filter w g A).eq.symm] at ht
  rw [← mul_assoc,orthogonal_zero,zero_mul,norm_zero,mul_zero] at ht
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right ht g.positive))

end FCI.Switch
