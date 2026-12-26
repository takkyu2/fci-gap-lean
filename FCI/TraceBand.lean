module

public import FCI.LocalBand

/-!
# Recentering the actual spectral band at the trace per state
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
namespace FCI.Box
open Cooling Fock Screen Flow Flow.Resolution


variable {L H N : ℕ} [NeZero L] [NeZero H] {K μ δ r M j a ε η s m b ρ : ℝ}
  {A B W : EndC L H} {T : Submodule ℂ (Space L H)} {x : Cell L H} {t : Twist}
  {hr : 0 < r} {w : Filtering.Window δ}

omit [NeZero L] [NeZero H]

theorem split_form (h : Stable T A) (ha : star A = A) (v : Space L H) :
    Cooling.val A v = Cooling.val A (T.starProjection v) +
      Cooling.val A (Tᗮ.starProjection v) := by
  have hd := h.off_zero ha
  rw [off_apply,sub_eq_zero] at hd
  calc
    _ = Cooling.val (diagonal T A) v := congrArg (fun B => Cooling.val B v) hd
    _ = _ := by
      rw [diagonal_apply,val_add,Cooling.val,Cooling.val,mul_apply_eq_comp,mul_apply_eq_comp,
        mul_apply_eq_comp,mul_apply_eq_comp,← T.inner_starProjection_left_eq_right,
        ← Tᗮ.inner_starProjection_left_eq_right]
      rfl

theorem trace_band {c d : ℝ} (h : Gap T A c η δ) (ht : finrank ℂ T = 3)
    (hd : ‖centeredPart T A‖ ≤ d) :
    Band T (centered A (thirdMean T A)) d (δ/2) := by
  let u := thirdMean T A
  let B := centered A u
  have hb : star B = B := Flow.centered_self h.self _
  have hi : Stable T B := by
    intro v hv
    rw [show B = A - (u:ℂ) • 1 from rfl,sub_apply,smul_apply,one_apply_eq_self]
    exact T.sub_mem (h.stable _ hv) (T.smul_mem _ hv)
  have hm : u ∈ Set.Icc (c-η) (c+η) := by
    apply Mesh.mean_range ht
    intro v
    have hx := h.band.lower v.val
    have hy := h.band.upper _ v.property
    rw [centered_val] at hx hy
    constructor <;> linarith only [hx,hy]
  have ho (v) (hv : v ∈ Tᗮ) : δ/2*‖v‖^2 ≤ Cooling.val B v := by
    have hx := h.band.outside _ hv
    have hy : u ≤ c + δ/2 := by linarith only [hm.2,h.thin,h.positive]
    unfold B
    rw [centered_val] at hx ⊢
    linarith only [hx,mul_le_mul_of_nonneg_right hy (sq_nonneg ‖v‖)]
  have ht' (v) (hv : v ∈ T) : |Cooling.val B v| ≤ d*‖v‖^2 := by
    have he := (val_bound (centeredPart T A) v).trans (mul_le_mul_of_nonneg_right hd (sq_nonneg _))
    rw [centeredPart_form,Submodule.starProjection_eq_self_iff.mpr hv,deviation,sub_apply,
      smul_apply,smul_eq_mul,mul_comm] at he
    unfold B
    rw [centered_val]
    exact he
  refine ⟨hb,fun v => ?_,fun v hv => (abs_le.mp (ht' v hv)).2,ho⟩
  have hn := (norm_nonneg _).trans hd
  have hl := (abs_le.mp (ht' _ (T.starProjection_apply_mem v))).1
  have he := ho _ (Tᗮ.starProjection_apply_mem v)
  change _ ≤ Cooling.val B v
  rw [split_form hi hb]
  rw [neg_mul]
  exact (neg_le_neg (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (T.norm_starProjection_apply_le v) 2) hn)).trans
    (hl.trans (le_add_of_nonneg_right ((mul_nonneg (half_pos h.positive).le (sq_nonneg _)).trans he)))

end FCI.Box
