module

public import FCI.SwitchEven

/-!
# Stretched exponential control of the crossed-current commutator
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

variable {κ C : ℝ}

def Growth (κ : ℝ) (H A B : Obs E) (C : ℝ) : Prop :=
  ∀ t : ℝ, ‖bracket A (orbit H B t)‖ ≤ C*exp (κ*√|t|)

omit [FiniteDimensional ℂ E] in
theorem Growth.nonneg (h : Growth κ H A B C) : 0 ≤ C := by
  simpa only [abs_zero,sqrt_zero,mul_zero,exp_zero,mul_one] using (norm_nonneg _).trans (h 0)

theorem large_time (κ : ℝ) (hk : 0 ≤ κ) (s t : ℝ) :
    exp (κ*√|s+t|) ≤ exp (κ*√|s|)*exp (κ*√|t|) := by
  rw [← exp_add,← mul_add]
  apply exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ hk
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_sqrt (abs_nonneg _),add_sq,sq_sqrt (abs_nonneg _),sq_sqrt (abs_nonneg _)]
  exact (abs_add_le ..).trans (add_le_add_left (le_add_of_nonneg_right (by positivity)) _)

def measureAt (H A : Obs E) (s : ℝ) : Obs E →L[ℂ] Obs E :=
  (adjointAction A).comp (evolve (generator H) s)

omit [FiniteDimensional ℂ E] in
theorem measureAt_apply (H A B : Obs E) (s : ℝ) :
    measureAt H A s B = bracket A (orbit H B s) := by
  rw [measureAt,ContinuousLinearMap.comp_apply,action]
  rfl

theorem Growth.primitive (h : Growth κ H A B C) (hk : 0 ≤ κ) (s t : ℝ) :
    ‖measureAt H A s (Flow.primitive H B t)‖ ≤
      C*exp (κ*√|s|)*(1+|t|)*exp (κ*√|t|) := by
  have hn := h.nonneg
  have hi (u) (hu : u ∈ Set.uIoc (0:ℝ) t) : ‖measureAt H A s (orbit H B u)‖ ≤
      C*exp (κ*√|s|)*exp (κ*√|t|) := by
    have he := Set.abs_sub_left_of_mem_uIcc (Set.uIoc_subset_uIcc hu)
    rw [sub_zero,sub_zero] at he
    rw [measureAt_apply,← orbit_add]
    refine (h _).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hn
    exact (large_time κ hk s u).trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sqrt_le_sqrt he) hk)) (exp_pos _).le)
  rw [Flow.primitive,← (measureAt H A s).intervalIntegral_comp_comm
    ((orbit_cont ..).intervalIntegrable ..)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hi).trans ?_
  rw [sub_zero,mul_right_comm]
  gcongr
  linarith

theorem Growth.step (h : Growth w.κ H A B C) (hh : star H = H) :
    Growth w.κ H A (transport w H B) (C*w.mass) := by
  intro s
  rw [← measureAt_apply,transport,map_smul,norm_smul,Complex.norm_I,one_mul,Flow.average,
    ← (measureAt H A s).integral_comp_comm (primitive_int w hh B)]
  simp only [← Complex.coe_smul,map_smul]
  simp only [Complex.coe_smul]
  rw [mul_right_comm C w.mass]
  exact average_bound w (X := fun t => measureAt H A s (Flow.primitive H B t))
    (h.primitive w.pos.le s)

theorem Growth.twice (h : Growth w.κ H A B C) (hh : star H = H) :
    Growth w.κ H A (square w H B) (C*w.mass^2) := by
  rw [sq,← mul_assoc]
  exact (h.step w hh).step w hh

end FCI.Switch
