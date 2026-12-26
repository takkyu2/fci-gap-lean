module

public import FCI.SignalCurvature

/-!
# Simultaneously detectable sites on one pure state
-/

@[expose] public section
noncomputable section
open Finset Metric
namespace FCI.Signal
open Cooling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {W : Submodule ℂ E} {δ : ℝ} {v : E}
  {I : Type} {X : I → Obs E} {s : Finset I}

theorem maximum (X : I → Obs E) (s : Finset I) (δ : ℝ) (hv : v ∈ W) (hn : ‖v‖ = 1) :
    ∃ w, Maximizes X s W δ w := by
  have hc : Continuous (score X s δ) := by
    unfold score
    exact continuous_finsetSum _ (fun i _ => by fun_prop)
  have hk := (isCompact_sphere (0:E) 1).inter_right W.isClosed_of_finiteDimensional
  obtain ⟨w,⟨hw,he⟩,hh⟩ := hk.exists_isMaxOn ⟨v,by simpa using hn,hv⟩ hc.continuousOn
  exact ⟨w,he,by simpa using hw,fun u hu h => hh ⟨by simpa using h,hu⟩⟩

theorem Maximizes.variance (h : Maximizes X s W δ v) (hd : 0 ≤ δ) {i : I} (hi : i ∈ s)
    (hs : star (X i) = X i) (hw : ∀ w ∈ W, X i w ∈ W) :
    δ^2*(‖X i (X i v)‖^2 - (‖X i v‖^2)^2 - δ/4*‖X i v‖^2) ≤
      Cooling.val (twice (X i) (slope X s δ v)) v := by
  have ht (u) (hu : u ∈ W) : Cooling.val (slope X s δ v) u ≤
      Cooling.val (slope X s δ v) v * ‖u‖^2 := by
    simpa only [mul_zero,zero_mul,add_zero,zero_pow (by decide : 2 ≠ 0),sub_zero] using
      h.scaled hd hi 0 hu
  rw [twice_peak hs h.1 h.2.1 (hw _ (hw _ h.1)) ht]
  linarith only [h.scaled hd hi (δ/2) (hw _ h.1)]

theorem Maximizes.count (h : Maximizes X s W δ v) (hd : δ ∈ Set.Icc (0:ℝ) 1)
    (hx : ∀ i ∈ s, star (X i) = X i ∧ ‖X i‖ ≤ 1 ∧ ∀ w ∈ W, X i w ∈ W) :
    δ^2 * score X s δ v ≤ (∑ i ∈ s, Cooling.val (twice (X i) (slope X s δ v)) v) +
      2*δ^2*(s.filter fun i => δ/4 ≤ ‖X i v‖^2).card := by
  rw [score,mul_sum,mul_comm (2*δ^2),← nsmul_eq_mul,← sum_const,Finset.sum_filter,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨hs,hn,hw⟩ := hx i hi
  have hu := h.variance hd.1 hi hs hw
  let q := ‖X i v‖^2
  have hq : 0 ≤ q := sq_nonneg _
  have hq' : q ≤ 1 := pow_le_one₀ (norm_nonneg _)
    (((X i).le_opNorm _).trans (by rw [h.2.1,mul_one]; exact hn))
  suffices hh : q^2 + δ/2*q^2 - 3*δ/4*q ≤ if δ/4 ≤ q then 2 else 0 by
    have he := mul_le_mul_of_nonneg_left hh (sq_nonneg δ)
    change δ^2 * (_ - δ*q + δ/2*q^2) ≤ _ + (if δ/4 ≤ q then 2*δ^2 else 0)
    unfold q at *
    split <;> split_ifs at he <;> linarith only [hu,he]
  have ht := mul_le_mul_of_nonneg_right hd.2 (sq_nonneg q)
  split
  · nlinarith only [ht,mul_nonneg hd.1 hq,hq',mul_le_mul_of_nonneg_right hq' hq]
  next hl => nlinarith only [ht,mul_le_mul_of_nonneg_right (not_le.mp hl).le hq,mul_nonneg hd.1 hq]

end FCI.Signal
