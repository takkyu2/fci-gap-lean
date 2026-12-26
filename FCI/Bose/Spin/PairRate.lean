module

public import FCI.Bose.Spin.PairTrace
public import FCI.CoherentBound

/-!
# Uniform switching estimate about one half
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Box Fock Cooling Screen Flow Flow.Resolution
open Box.Flux (Field Along Axis cell_bound phased Budget Terms total sum_bound total_bracket
    Square act field act_apply act_mul act_matrix field_along op_along along_variation
    Approximation approx_variation bracket_size curvature_scale propagation propagation_anti
    Control controls error_drop)
namespace Response
open Box.Flux (unitHall unit_norm)

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {A B H K U : Obs E} {s t c a b M ε η δ : ℝ}
    {V W : Submodule ℂ E} {u v : E}

variable {α β ω γ ξ : ℝ} {X Y Z P Q : Obs E}

open Switch Filtering
variable {C κ : ℝ}

theorem half_projection (V : Submodule ℂ E) : ‖(1/2:ℂ) • V.starProjection‖ ≤ 1 := by
  rw [norm_smul,norm_div,norm_one,Complex.norm_ofNat]
  exact (mul_le_of_le_one_right (by norm_num) (proj_norm V)).trans (by norm_num)

theorem pair_rapid_bound (hh : star H = H) (hs : 0 < s) (he : s ≤ η)
    (h : Growth κ H A B C) (V : Submodule ℂ E) :
    ‖response H A B V.starProjection η - (1/2:ℂ) • V.starProjection‖ ≤ rapid κ s C * η^2 := by
  have h₁ := h.raw_bound hh hs he
  have h₂ := fast_nn hs h.nonneg κ
  have hu := hs.trans_le he
  have hx := (compress_norm (proj_norm V) _).trans h₁
  have hz : ‖response H A B V.starProjection η‖ ≤ 8*((2*Switch.fast κ s C)/(2*s)) := by
    rw [hall_factor,norm_smul,norm_smul,norm_inv,rate_size hu,← div_eq_inv_mul]
    exact mul_le_mul unit_norm (div_le_div₀ (by positivity) hx (by positivity) (by gcongr))
      (by positivity) (by norm_num)
  refine (norm_sub_le ..).trans ((add_le_add hz (half_projection V)).trans ?_)
  have hm := rapid_nn hs h.nonneg κ
  exact le_trans (le_of_eq (by unfold rapid; field_simp : _ = rapid κ s C * s^2))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le he 2) hm)
end

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {A B H K U : Obs E} {s t c a b M ε η δ : ℝ}
    {V W : Submodule ℂ E} {u v : E}

variable {α β ω γ ξ : ℝ} {X Y Z P Q : Obs E}

variable (w : Filtering.Window (δ/2)) (g : Gap V H c ε δ)

open Switch Filtering
variable {C ζ : ℝ}

variable {w}

theorem currents_rate (h : Currents w V H A B ε M C) (g : Gap V H c ε δ)
    (he : 0 < η) (hu : η ≤ 1)
    (hv : Variation H V.starProjection A X) (hy : Variation H V.starProjection B Y)
    (hp : ‖unitHall • (V.starProjection*Resolution.bracket X Y*V.starProjection) -
      (1/2:ℂ) • V.starProjection‖ ≤ ζ) :
    ‖response H A B V.starProjection η - (1/2:ℂ) • V.starProjection‖ ≤
      Switch.factor w C*η^2 + (ζ + 144*ε*M^6)/η^2 := by
  have hz := (norm_nonneg _).trans hp
  have hc := h.growth.nonneg
  have ht := rapid_nn (small_pos w) hc w.κ
  have hn := g.nn
  rw [Switch.factor,add_mul,add_div]
  rcases le_total η (small w) with hs|hs
  · refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add (h.slow g he hu hs hv hy) hp).trans ?_)
    have hr : ζ ≤ ζ/η^2 := (le_div_iff₀ (by positivity)).mpr
      (mul_le_of_le_one_right hz (pow_le_one₀ he.le hu))
    linarith only [hr,mul_nonneg ht (sq_nonneg η)]
  refine (pair_rapid_bound g.self (small_pos w) hs h.growth V).trans ?_
  exact le_trans (le_add_of_nonneg_left (by positivity)) (le_add_of_nonneg_right (by positivity))
end

end Response

end FCI.Bose.Spin
