module

public import FCI.HomogeneousPath

/-!
# A relative form estimate for the derivative of an exactly flat zero band
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Flow
open Cooling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {A B H K U : Obs E} {s t : ℝ}

open Filtering
variable {Δ C : ℝ} {Y J G : ℝ → Obs E} {Q : Obs E}

variable {V : Submodule ℂ E}

theorem Stable.split (h : Stable V H) (hs : star H = H) (v : E) :
    Cooling.val H v = Cooling.val H (V.starProjection v) +
      Cooling.val H (v-V.starProjection v) := by
  let u := V.starProjection v
  have hx : u ∈ V := V.starProjection_apply_mem v
  have hy := V.sub_starProjection_mem_orthogonal v
  have hz (w : E) (hw : w ∈ Vᗮ) :
      Cooling.val H (u+w) = Cooling.val H u + Cooling.val H w := by
    simp only [Cooling.val,map_add,inner_add_left,inner_add_right,
      Submodule.inner_right_of_mem_orthogonal hx (h.ortho hs w hw),
      Submodule.inner_left_of_mem_orthogonal (h _ hx) hw,zero_add,add_zero,Complex.add_re]
  exact (congrArg (Cooling.val H) (add_sub_cancel u v).symm).trans (hz _ hy)

variable (h : Floor V Δ H)
include h

theorem Floor.off_form (v : E) :
    2*Δ*‖v-V.starProjection v‖^2 ≤ Cooling.val H v := by
  rw [h.stable.split h.self v,h.val_zero (V.starProjection_apply_mem v),zero_add]
  exact h.lower _ (V.sub_starProjection_mem_orthogonal v)

theorem Floor.speed_bound (b : Window Δ) (ha : star A = A)
    (hz : ∀ u ∈ V, Cooling.val A u = 0) (hc : ‖A‖ ≤ C) (v : E) :
    |Cooling.val (filtered b H A) v| ≤ C*b.mass/(2*Δ) * Cooling.val H v := by
  have hs := h.initial.filtered_stable b h.self h.stable A
  have he : H (V.starProjection v) = ((0:ℝ):ℂ) • (V.starProjection v) := by
    rw [h.zero _ (V.starProjection_apply_mem v),Complex.ofReal_zero,zero_smul]
  have hd := h.pos
  have hh : |(0:ℝ)-0| ≤ Δ/6 := by rw [sub_self,abs_zero]; positivity
  have hi : Cooling.val (filtered b H A) (V.starProjection v) = 0 := by
    rw [Cooling.val,filtered_on b h.self he he hh]
    exact hz _ (V.starProjection_apply_mem v)
  rw [hs.split (filtered_self b h.self ha) v,hi,zero_add]
  refine (val_bound _ _).trans ?_
  have hu := (orbit_mass b h.self A).trans (mul_le_mul_of_nonneg_right hc b.mass_nn)
  refine (mul_le_mul_of_nonneg_right hu (sq_nonneg _)).trans ?_
  have hnn := (norm_nonneg _).trans hu
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (h.off_form v)
    (div_nonneg hnn (by positivity)))
  field_simp

end FCI.Flow
