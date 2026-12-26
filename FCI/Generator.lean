module

public import FCI.TimePrimitive

/-!
# Weighted Heisenberg averages and the transport generator
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Flow
open Cooling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {A B H K U : Obs E} {s t : ℝ}

open Filtering Real

variable {Δ : ℝ} (b : Window Δ)

def average (X : ℝ → Obs E) := ∫ t, b.w t • X t

def filtered (H A : Obs E) := average b (orbit H A)
def transport (H A : Obs E) := Complex.I • average b (primitive H A)

variable {X : ℝ → Obs E} {C : ℝ}

theorem average_int (hx : Continuous X) (hc : 0 ≤ C)
    (h : ∀ t, ‖X t‖ ≤ C*(1+|t|)) : Integrable (fun t => b.w t • X t) := by
  refine (b.weight.const_mul C).mono'
    (b.measurable.aestronglyMeasurable.smul hx.aestronglyMeasurable)
    (Eventually.of_forall fun t => ?_)
  rw [norm_smul,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (h t) (abs_nonneg _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (b.total t) hc

omit [FiniteDimensional ℂ E] in
theorem average_bound
    (h : ∀ t, ‖X t‖ ≤ C*(1+|t|)*Real.exp (b.κ*√|t|)) :
    ‖average b X‖ ≤ C*b.mass := by
  rw [average,Window.mass,← integral_const_mul]
  apply norm_integral_le_of_norm_le (b.weight.const_mul C)
  refine Eventually.of_forall fun t => ?_
  rw [norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (h t) (abs_nonneg _)).trans_eq (by ring)

theorem orbit_int (h : star H = H) (A : Obs E) :
    Integrable (fun t => b.w t • orbit H A t) :=
  average_int b (orbit_cont ..) (norm_nonneg A) fun t =>
    (orbit_norm h A t).trans (le_mul_of_one_le_right (norm_nonneg _)
      (le_add_of_nonneg_right (abs_nonneg _)))

theorem primitive_int (h : star H = H) (A : Obs E) :
    Integrable (fun t => b.w t • primitive H A t) :=
  average_int b (primitive_cont ..) (norm_nonneg A) fun t =>
    (primitive_norm h A t).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))

theorem orbit_mass (h : star H = H) (A : Obs E) : ‖filtered b H A‖ ≤ ‖A‖*b.mass := by
  apply average_bound b
  intro t
  exact (orbit_norm h A _).trans ((le_mul_of_one_le_right (norm_nonneg _)
    (le_add_of_nonneg_right (abs_nonneg _))).trans (le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp_iff.mpr (mul_nonneg b.pos.le (Real.sqrt_nonneg _)))))

theorem primitive_mass (h : star H = H) (A : Obs E) : ‖transport b H A‖ ≤ ‖A‖*b.mass := by
  rw [transport,norm_smul,Complex.norm_I,one_mul]
  apply average_bound b
  intro t
  exact (primitive_norm h A t).trans ((mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)).trans (le_mul_of_one_le_right
      (by positivity) (Real.one_le_exp_iff.mpr (mul_nonneg b.pos.le (Real.sqrt_nonneg _)))))

theorem average_star (hi : Integrable (fun t => b.w t • X t))
    (h : ∀ t, star (X t) = X t) : star (average b X) = average b X := by
  refine ((realStar (E := E)).integral_comp_comm hi).symm.trans ?_
  simp only [realStar_apply,star_smul,star_trivial,h,average]

theorem filtered_self (h : star H = H) (ha : star A = A) :
    star (filtered b H A) = filtered b H A :=
  average_star b (orbit_int b h A) (orbit_star h ha)

theorem transport_skew (h : star H = H) (ha : star A = A) :
    star (transport b H A) = -transport b H A :=
  imaginary (average_star b (primitive_int b h A) (primitive_star h ha))

end FCI.Flow
