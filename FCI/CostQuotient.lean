module

public import FCI.Jets
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Algebra of estimates uniform over arbitrary Hilbert spaces

The index may include all boxes, boundary conditions, cells and vectors.
Small means bounded with a common constant by the specified cost, including
at its zeros. This is an ordinary algebraic quotient, with no closure.
-/

@[expose] public section
noncomputable section
namespace FCI.Estimate

variable {X : Type} {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace ℂ (E x)]

def small (d : X → ℝ) : Submodule ℂ (∀ x, E x) where
  carrier := {v | ∃ C ≥ (0:ℝ), ∀ x, ‖v x‖^2 ≤ C*d x}
  zero_mem' := ⟨0,le_rfl,by simp⟩
  add_mem' := by
    rintro u v ⟨B,hB,h⟩ ⟨C,hC,k⟩
    refine ⟨2*B+2*C,by positivity,fun x => ?_⟩
    simp only [Pi.add_apply]
    linarith only [h x,k x,pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (u x) (v x)) 2,
      sq_nonneg (‖u x‖ - ‖v x‖)]
  smul_mem' := by
    rintro a v ⟨C,hC,h⟩
    refine ⟨‖a‖^2*C,by positivity,fun x => ?_⟩
    rw [Pi.smul_apply,norm_smul,mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h x) (sq_nonneg _)

variable {d : X → ℝ}

theorem small_iff {v : ∀ x, E x} :
    v ∈ small d ↔ ∃ C ≥ (0:ℝ), ∀ x, ‖v x‖^2 ≤ C*d x := Iff.rfl

def Uniform (a : ∀ x, E x →ₗ[ℂ] E x) :=
  ∃ C ≥ (0:ℝ), ∀ x (v : E x), ‖a x v‖^2 ≤ C*‖v‖^2

variable {a : ∀ x, E x →ₗ[ℂ] E x}

theorem Uniform.preserve (h : Uniform a) {v : ∀ x, E x} (hv : v ∈ small d) :
    (fun x => a x (v x)) ∈ small d := by
  obtain ⟨B,hB,h⟩ := h
  obtain ⟨C,hC,k⟩ := small_iff.mp hv
  refine ⟨B*C,by positivity,fun x => ?_⟩
  rw [mul_assoc]
  exact (h _ _).trans (mul_le_mul_of_nonneg_left (k x) hB)

abbrev ModCost (E : X → Type) [∀ x, NormedAddCommGroup (E x)]
    [∀ x, NormedSpace ℂ (E x)] (d : X → ℝ) := (∀ x, E x) ⧸ small (E := E) d

def Uniform.action (h : Uniform a) (d : X → ℝ) :
    ModCost E d →ₗ[ℂ] ModCost E d :=
  (small (E := E) d).mapQ (small (E := E) d) (LinearMap.piMap a)
    (fun v hv => h.preserve (d := d) (v := v) hv)

def proj (d : X → ℝ) : (∀ x, E x) →ₗ[ℂ] ModCost E d := (small (E := E) d).mkQ

theorem proj_zero (v : ∀ x, E x) : proj d v = 0 ↔ v ∈ small d :=
  Submodule.Quotient.mk_eq_zero _

theorem Uniform.proj_apply (h : Uniform a) (v : ∀ x, E x) :
    h.action d (proj d v) = proj d (fun x => a x (v x)) :=
  rfl

end FCI.Estimate
