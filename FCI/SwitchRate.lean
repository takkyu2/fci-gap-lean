module

public import FCI.SwitchSlow
public import FCI.SwitchFastCost

/-!
# Coherent Hall response at every switching rate up to one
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

open Box.Flux
variable {C ζ : ℝ}

def factor (C : ℝ) := 16*C*w.mass^4 + rapid w.κ (small w) C

theorem positive (hc : 0 ≤ C) : 0 ≤ factor w C := by
  have hu := rapid_nn (small_pos w) hc w.κ
  unfold factor
  positivity

variable {w}

theorem Currents.rate (h : Currents w V H A B ε M C) (g : Gap V H c ε δ)
    (he : 0 < η) (hu : η ≤ 1)
    (hv : Variation H V.starProjection A X) (hy : Variation H V.starProjection B Y)
    (hp : ‖unitHall • (V.starProjection*bracket X Y*V.starProjection) -
      (1/3:ℂ) • V.starProjection‖ ≤ ζ) :
    ‖response H A B V.starProjection η - (1/3:ℂ) • V.starProjection‖ ≤
      factor w C*η^2 + (ζ + 144*ε*M^6)/η^2 := by
  have hz := (norm_nonneg _).trans hp
  have hc := h.growth.nonneg
  have ht := rapid_nn (small_pos w) hc w.κ
  have hn := g.nn
  rw [factor,add_mul,add_div]
  rcases le_total η (small w) with hs|hs
  · refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add (h.slow g he hu hs hv hy) hp).trans ?_)
    have hr : ζ ≤ ζ/η^2 := (le_div_iff₀ (by positivity)).mpr
      (mul_le_of_le_one_right hz (pow_le_one₀ he.le hu))
    linarith only [hr,mul_nonneg ht (sq_nonneg η)]
  refine (rapid_bound g.self (small_pos w) hs h.growth V).trans ?_
  exact le_trans (le_add_of_nonneg_left (by positivity)) (le_add_of_nonneg_right (by positivity))

end FCI.Switch
