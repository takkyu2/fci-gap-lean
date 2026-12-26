module

public import FCI.PatchCharge

/-!
# A minimum principle for finite, norm-preserving replacement operations

We use linear maps on real-valued functions. No infinitesimal limit or
exponential of a generator is required.
-/

@[expose] public section
noncomputable section
open Module Finset Metric
namespace FCI.Fock

variable {ι : Type} [Fintype ι] [DecidableEq ι] {f g : State ι → ℝ}

structure Regular (f : State ι → ℝ) : Prop where
  cont : Continuous f
  scale : Quad f

namespace Regular

theorem zero (h : Regular f) : f 0 = 0 := by
  simpa using h.scale 0 0

theorem add (h : Regular f) (k : Regular g) : Regular (f+g) :=
  ⟨h.cont.add k.cont,fun a v => by simp only [Pi.add_apply,h.scale a,k.scale a,mul_add]⟩

theorem sub (h : Regular f) (k : Regular g) : Regular (f-g) :=
  ⟨h.cont.sub k.cont,fun a v => by simp only [Pi.sub_apply,h.scale a,k.scale a,mul_sub]⟩

theorem smul (c : ℝ) (h : Regular f) : Regular (c • f) :=
  ⟨h.cont.const_smul c,fun a v => by
    simp only [Pi.smul_apply,smul_eq_mul,h.scale a,mul_left_comm c]⟩

theorem sum {I : Type} {w : I → State ι → ℝ} (s : Finset I)
    (h : ∀ i ∈ s, Regular (w i)) : Regular (fun v => ∑ i ∈ s, w i v) := by
  refine ⟨continuous_finsetSum s fun i hi => (h i hi).cont,fun a v => ?_⟩
  rw [mul_sum]
  exact sum_congr rfl fun i hi => (h i hi).scale a v

theorem op (A : Op ι) : Regular (fun v => ‖A v‖^2) :=
  ⟨A.continuous_of_finiteDimensional.norm.pow 2,fun a v => by rw [map_smul,norm_smul,mul_pow]⟩

theorem norm : Regular (fun v : State ι => ‖v‖^2) := op LinearMap.id

theorem minimum (h : Regular f) {v : State ι} (hv : f v < 0) :
    ∃ w, ‖w‖ = 1 ∧ f w < 0 ∧ ∀ u, f w * ‖u‖^2 ≤ f u := by
  have hz : v ≠ 0 := fun he => (by rw [he,h.zero] at hv; exact lt_irrefl _ hv)
  have hi {u : State ι} (hu : u ≠ 0) : (‖u‖:ℂ)⁻¹ • u ∈ sphere (0:State ι) 1 :=
    mem_sphere.mpr (by rw [dist_zero_right]; exact norm_smul_inv_norm hu)
  obtain ⟨w,hw,hl⟩ := (isCompact_sphere (0 : State ι) 1).exists_isMinOn
    ⟨_,hi hz⟩ h.cont.continuousOn
  have hw' : ‖w‖ = 1 := by simpa [mem_sphere] using hw
  have hb (u : State ι) : f w * ‖u‖^2 ≤ f u := by
    by_cases he : u = 0
    · simp [he,h.zero]
    have ht : f w ≤ f ((‖u‖:ℂ)⁻¹ • u) := hl (hi he)
    rw [h.scale,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
      inv_pow,← div_eq_inv_mul] at ht
    exact (le_div_iff₀ (pow_pos (norm_pos_iff.mpr he) _)).mp ht
  exact ⟨w,hw',neg_of_mul_neg_left ((hb v).trans_lt hv) (sq_nonneg _),hb⟩

end Regular

abbrev Drive (ι : Type) [Fintype ι] [DecidableEq ι] := Module.End ℝ (State ι → ℝ)

def MinimumRule (A : Drive ι) :=
  ∀ (f : State ι → ℝ) (w : State ι), ‖w‖ = 1 →
    (∀ u, f w * ‖u‖^2 ≤ f u) → 0 ≤ A f w

def change {I : Type} [Fintype I] (T : State ι → I → State ι) : Drive ι where
  toFun f v := (∑ i, f (T v i)) - f v
  map_add' f g := funext fun v => by simp [sum_add_distrib]; ring
  map_smul' c f := funext fun v => by simp [← mul_sum,mul_sub]

theorem change_rule {I : Type} [Fintype I] {T : State ι → I → State ι}
    (h : ∀ v, ∑ i, ‖T v i‖^2 = ‖v‖^2) : MinimumRule (change T) := by
  intro f w hw hm
  apply sub_nonneg.mpr
  have hh := sum_le_sum (s := univ) (fun i _ => hm (T w i))
  rw [← mul_sum,h,hw,one_pow,mul_one] at hh
  exact hh

theorem MinimumRule.sum {I : Type} {A : I → Drive ι} (s : Finset I)
    (h : ∀ i ∈ s, MinimumRule (A i)) : MinimumRule (∑ i ∈ s, A i) := by
  intro f w hw hm
  rw [LinearMap.sum_apply,Finset.sum_apply]
  exact sum_nonneg fun i hi => h i hi f w hw hm

theorem MinimumRule.smul {A : Drive ι} (h : MinimumRule A) {c : ℝ} (hc : 0 ≤ c) :
    MinimumRule (c • A) := fun f w hw hm => mul_nonneg hc (h f w hw hm)

theorem MinimumRule.nonnegative {A : Drive ι} (h : MinimumRule A) (hf : Regular f)
    (hn : ∀ v, f v < 0 → A f v < 0) : 0 ≤ f := by
  intro v
  by_contra! he
  obtain ⟨w,hw,hk,ht⟩ := hf.minimum he
  exact not_lt.mpr (h f w hw ht) (hn w hk)

end FCI.Fock
