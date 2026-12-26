module

public import FCI.Convolution

/-!
# Geometric inversion with control of real-space coefficients
-/

@[expose] public section
noncomputable section
open Real
namespace FCI.Harmonic
open Box _root_.FCI.Frame

variable {r C : ℝ} {f : Twist → ℂ}

theorem add_series {ι : Type*} (hr : 0 ≤ r) {F : ι → Twist → ℂ} {B : ι → ℝ}
    (hs : HasSum B C) (h : ∀ i, Budget r (B i) (F i))
    (hv : ∀ t, HasSum (fun i => F i t) (f t)) : Budget r C f := by
  choose a ha hb using h
  let u := fun z : ι × Site => cost r (a z.1) z.2
  let v := fun z : ι × Site => a z.1 z.2
  have hl : Summable (fun i => mass r (a i)) :=
    hs.summable.of_nonneg_of_le (fun i => mass_nn r _) hb
  have hu : Summable u := (summable_prod_of_nonneg (f := u) (fun z => cost_nn r (a z.1) z.2)).mpr
    ⟨fun i => (ha i).finite,hl⟩
  apply group Prod.snd v hu
  · rw [show (fun i : ι × Site => weight r i.2 * ‖v i‖) = u from rfl,hu.tsum_prod]
    exact (hl.tsum_le_tsum hb hs.summable).trans hs.tsum_eq.le
  · intro t
    have hh : Summable (fun z : ι × Site => character z.2 t * v z) := by
      apply hu.of_norm_bounded
      intro z
      rw [norm_mul,unit]
      exact mul_le_mul_of_nonneg_right (weight_one hr _) (norm_nonneg _)
    rw [hh.hasSum_iff,hh.tsum_prod]
    exact (tsum_congr fun i => (ha i).value t |>.tsum_eq).trans (hv t).tsum_eq

theorem Budget.mono (h : Budget r C f) {B : ℝ} (hb : C ≤ B) : Budget r B f := by
  obtain ⟨a,ha,hc⟩ := h
  exact ⟨a,ha,hc.trans hb⟩

theorem Budget.pow (hr : 0 ≤ r) (h : Budget r C f) (n : ℕ) :
    Budget r (C^n) (fun t => f t ^ n) := by
  induction n with
  | zero => simpa using const r 1
  | succ n ih => simpa only [pow_succ] using ih.mul hr h

theorem Budget.bound (hr : 0 ≤ r) (h : Budget r C f) (t : Twist) : ‖f t‖ ≤ C := by
  obtain ⟨_,ha,hc⟩ := h
  exact (ha.bound hr t).trans hc

theorem Budget.neumann (hr : 0 ≤ r) (h : Budget r C f) (hc : C < 1) :
    Budget r (1-C)⁻¹ (fun t => (1-f t)⁻¹) :=
  add_series (F := fun n t => f t ^ n) hr (hasSum_geometric_of_lt_one h.nn hc)
    (fun n => h.pow hr n) fun t => hasSum_geometric_of_norm_lt_one
      ((h.bound hr t).trans_lt hc)

theorem Budget.attenuation (hr : 0 ≤ r) (h : Budget r C f) (hc : C < 1)
    {c : ℝ} (hm : c ≤ 1) :
    Budget r ((1-c+C)*(1-C)⁻¹) (fun t => 1-(c:ℂ)*(1-f t)⁻¹) := by
  have hu : Budget r (1-c) (fun _ => 1-(c:ℂ)) := by
    simpa only [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hm)] using const r (1-(c:ℂ))
  have he := (hu.add h.neg).mul hr (h.neumann hr hc)
  have hf (t) : (1-(c:ℂ)+ -f t) * (1-f t)⁻¹ = 1-(c:ℂ)*(1-f t)⁻¹ := by
    have hn : 1-f t ≠ 0 := by
      intro hn
      have h' := (h.bound hr t).trans_lt hc
      rw [← sub_eq_zero.mp hn,norm_one] at h'
      exact lt_irrefl _ h'
    field_simp
    ring
  rw [funext hf] at he
  exact he

end FCI.Harmonic
