module

public import FCI.SwitchFast
public import FCI.SwitchNorm

/-!
# Direct uniform estimate for fast switching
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

open Box.Flux
variable {C κ : ℝ}

def rapid (κ s C : ℝ) := (8*((2*fast κ s C)/(2*s)) + 1)/s^2

theorem fast_nn (hs : 0 < s) (hc : 0 ≤ C) (κ : ℝ) : 0 ≤ fast κ s C := by
  unfold fast
  positivity

theorem rapid_nn (hs : 0 < s) (hc : 0 ≤ C) (κ : ℝ) : 0 ≤ rapid κ s C := by
  have hi := fast_nn hs hc κ
  unfold rapid
  positivity

theorem third (V : Submodule ℂ E) : ‖(1/3:ℂ) • V.starProjection‖ ≤ 1 := by
  rw [norm_smul,norm_div,norm_one,Complex.norm_ofNat]
  exact (mul_le_of_le_one_right (by norm_num) (proj_norm V)).trans (by norm_num)

theorem rapid_bound (hh : star H = H) (hs : 0 < s) (he : s ≤ η)
    (h : Growth κ H A B C) (V : Submodule ℂ E) :
    ‖response H A B V.starProjection η - (1/3:ℂ) • V.starProjection‖ ≤ rapid κ s C * η^2 := by
  have h₁ := h.raw_bound hh hs he
  have h₂ := fast_nn hs h.nonneg κ
  have hu := hs.trans_le he
  have hx := (compress_norm (proj_norm V) _).trans h₁
  have hz : ‖response H A B V.starProjection η‖ ≤ 8*((2*fast κ s C)/(2*s)) := by
    rw [hall_factor,norm_smul,norm_smul,norm_inv,rate_size hu,← div_eq_inv_mul]
    exact mul_le_mul unit_norm (div_le_div₀ (by positivity) hx (by positivity) (by gcongr))
      (by positivity) (by norm_num)
  refine (norm_sub_le ..).trans ((add_le_add hz (third V)).trans ?_)
  have hm := rapid_nn hs h.nonneg κ
  exact le_trans (le_of_eq (by unfold rapid; field_simp : _ = rapid κ s C * s^2))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le he 2) hm)

end FCI.Switch
