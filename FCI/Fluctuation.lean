module

public import FCI.ParentBlind

/-!
# A variational method for finding simultaneous signals

At a maximizer of the sum of fourth moments with a penalty for weak
signals, take a supporting quadratic form. No measurement order or
ancillary system is needed. All variations stay in the same subspace.
-/

@[expose] public section
noncomputable section
open Finset
open scoped InnerProductSpace
namespace FCI.Signal
open Cooling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {I : Type} {δ : ℝ} (X : I → Obs E) (s : Finset I)

def score (δ : ℝ) (v : E) :=
  ∑ i ∈ s, (‖X i (X i v)‖^2 - δ*‖X i v‖^2 + δ/2*(‖X i v‖^2)^2)

def tangent (A : Obs E) (δ : ℝ) (v : E) :=
  star (A*A)*(A*A) - ((δ*(1-‖A v‖^2):ℝ):ℂ) • (star A*A)

def slope (δ : ℝ) (v : E) := ∑ i ∈ s, tangent (X i) δ v

theorem tangent_val (A : Obs E) (v w : E) :
    Cooling.val (tangent A δ v) w = ‖A (A w)‖^2 - δ*(1-‖A v‖^2)*‖A w‖^2 := by
  rw [tangent,val_sub,square_val,val_smul,square_val,mul_apply_eq_comp]

theorem rest (v w : E) :
    score X s δ w - score X s δ v =
      Cooling.val (slope X s δ v) w - Cooling.val (slope X s δ v) v +
        ∑ i ∈ s, δ/2*(‖X i w‖^2 - ‖X i v‖^2)^2 := by
  have he (u) : Cooling.val (slope X s δ v) u =
      ∑ i ∈ s, Cooling.val (tangent (X i) δ v) u := by
    simp only [slope,Cooling.val,sum_apply,inner_sum,Complex.re_sum]
  rw [he,he,score,score,← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [tangent_val,tangent_val]
  ring

theorem deviation (hd : 0 ≤ δ) {v w : E} (h : score X s δ w ≤ score X s δ v)
    {i : I} (hi : i ∈ s) (a : ℝ) :
    Cooling.val (slope X s δ v) w + δ*a*(‖X i w‖^2-‖X i v‖^2) -
      δ/2*a^2 ≤ Cooling.val (slope X s δ v) v := by
  have he := single_le_sum (f := fun j => δ/2*(‖X j w‖^2-‖X j v‖^2)^2)
    (fun _ _ => by positivity) hi
  linarith only [rest X s (δ := δ) v w,h,he,
    mul_nonneg hd (sq_nonneg (‖X i w‖^2-‖X i v‖^2-a))]

variable {X s} {W : Submodule ℂ E} {v : E}

def Maximizes (X : I → Obs E) (s : Finset I) (W : Submodule ℂ E) (δ : ℝ) (v : E) :=
  v ∈ W ∧ ‖v‖ = 1 ∧ ∀ w ∈ W, ‖w‖ = 1 → score X s δ w ≤ score X s δ v

theorem Maximizes.scaled (h : Maximizes X s W δ v) (hd : 0 ≤ δ)
    {i : I} (hi : i ∈ s) (a : ℝ) {u : E} (hu : u ∈ W) :
    Cooling.val (slope X s δ v) u + δ*a*(‖X i u‖^2-‖X i v‖^2*‖u‖^2) -
      δ/2*a^2*‖u‖^2 ≤ Cooling.val (slope X s δ v) v * ‖u‖^2 := by
  by_cases h₀ : u = 0
  · simp [h₀,Cooling.val]
  have hh := h.2.2 _ (W.smul_mem (‖u‖⁻¹:ℂ) hu) (norm_smul_inv_norm h₀)
  have he := deviation X s hd hh hi a
  rw [val_scale,map_smul,norm_smul,mul_pow,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_norm,
    inv_pow] at he
  have hn := norm_pos_iff.mpr h₀
  field_simp at he
  linarith only [he]

end FCI.Signal
