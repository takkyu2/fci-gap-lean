module

public import FCI.SwitchEven

/-!
# A finite-dimensional inverse for low switching rates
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

theorem absorb_half (ha : 0 ≤ a) (hc : c ≤ 1/2) (h : a ≤ b+c*a) : a ≤ 2*b := by
  linarith only [h,mul_le_mul_of_nonneg_right hc ha]

def small := (2*(1+w.mass))⁻¹

theorem small_pos : 0 < small w := by
  have hh := w.mass_nn
  unfold small
  positivity

theorem small_rate (he : 0 < η) (hs : η ≤ small w) : η^2 * w.mass^2 ≤ 1/2 := by
  have hh := w.mass_nn
  have hi : η*(2*(1+w.mass)) ≤ 1 := by
    rw [mul_comm,← le_div_iff₀' (by positivity),one_div]
    exact hs
  have hj : η*w.mass ≤ 1/2 := by linarith only [hi,he]
  rw [← mul_pow]
  exact (pow_le_pow_left₀ (by positivity) hj 2).trans (by norm_num)

theorem solve (hh : star H = H) (he : 0 < η) (hs : η ≤ small w) (B : Obs E) :
    ∃ X : Obs E, Solves w H B X η := by
  let T := (sourceMap w hh).toLinearMap
  let L : Module.End ℝ (Obs E) := 1 + η^2 • (T.comp T)
  have hl (A : Obs E) : L A = A+η^2 • square w H A := rfl
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro x hx
    rw [hl,add_eq_zero_iff_eq_neg] at hx
    have hi : ‖x‖ ≤ 0 + η^2*w.mass^2*‖x‖ := by
      conv_lhs => rw [hx,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg η)]
      exact (mul_le_mul_of_nonneg_left (square_cost w hh x) (sq_nonneg _)).trans_eq (by ring)
    have ht := absorb_half (norm_nonneg _) (small_rate w he hs) hi
    rw [mul_zero] at ht
    exact norm_le_zero_iff.mp ht
  obtain ⟨X,hx⟩ := (LinearMap.injective_iff_surjective.mp inj) (square w H B)
  rw [hl] at hx
  refine ⟨X,?_⟩
  unfold Solves
  rw [square,transport_sub w hh,transport_scale,transport_sub w hh,transport_scale]
  exact eq_sub_iff_add_eq.mpr hx

theorem Solves.norm (hx : Solves w H B X η) (hh : star H = H) (he : 0 < η) (hs : η ≤ small w) :
    ‖X‖ ≤ 2*(‖B‖*w.mass^2) := by
  apply absorb_half (norm_nonneg _) (small_rate w he hs)
  conv_lhs => rw [hx.expand w hh]
  apply (norm_sub_le ..).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg η)]
  exact add_le_add (square_cost w hh _) ((mul_le_mul_of_nonneg_left (square_cost w hh X)
    (sq_nonneg _)).trans_eq (by ring))

end FCI.Switch
