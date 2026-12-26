module

public import FCI.FlatCarry

/-!
# A symmetry need not be self-adjoint to commute with transport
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

namespace Flat
variable (b : Window Δ) (h : Flat Δ Y J)
include h

theorem symmetry (he : ∀ t ∈ Set.Icc (0:ℝ) 1, Commute Q (Y t)) (s : ℝ) :
    Commute Q (ordered (course b Y J) s) := by
  have hh (t) (ht : t ∈ Set.Icc (0:ℝ) 1) : Commute (star Q) (Y t) :=
    Commute.star_left (by rw [(h.floor t ht).self]; exact he t ht)
  have h₁ := h.path_symmetry b (Q := Q + star Q)
    (by rw [star_add,star_star,add_comm]) (fun t ht => (he t ht).add_left (hh t ht)) s
  have h₂ := h.path_symmetry b (Q := Complex.I • (Q - star Q))
    (by rw [star_smul,star_sub,star_star,← starRingEnd_apply,Complex.conj_I,
      neg_smul,← smul_neg,neg_sub]) (fun t ht =>
        ((he t ht).sub_left (hh t ht)).smul_left _) s
  have h₃ := h₂.eq
  rw [smul_mul_assoc,mul_smul_comm] at h₃
  have h₄ : Commute (Q - star Q) (ordered (course b Y J) s) :=
    smul_right_injective _ Complex.I_ne_zero h₃
  have h₅ := (h₁.add_left h₄).eq
  rw [show Q + star Q + (Q - star Q) = (2:ℂ) • Q by rw [two_smul]; abel,
    smul_mul_assoc,mul_smul_comm] at h₅
  exact smul_right_injective _ (by norm_num : (2:ℂ) ≠ 0) h₅

end Flat
end FCI.Flow
