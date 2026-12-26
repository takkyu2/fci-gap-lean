module

public import FCI.LinearMoment

/-!
# The interaction norm for individual polarized contact terms
-/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open Fock _root_.FCI.Frame Jets Harmonic

variable {L H : ℕ}

namespace MetricPath

open Radius (Series Distributed)
variable [NeZero L] [NeZero H] (θ : Twist) (x : Cell L H) {z : ℂ} {P : Envelope}

def SmallModes (P : Envelope) (θ : Twist) (x : Cell L H) (z : ℂ) :=
  ∀ i n, n ≤ 1 → Nonempty (RadialTerms x P.r 1 P.M (atCell (edge θ i) x z n))

def rad (P : Envelope) := P.r/4
theorem rad_pos (P : Envelope) : 0 < rad P := by unfold rad; have := P.pos; positivity

theorem twoTerms (h : SmallModes P θ x z) (i : TwoLeg) :
    Nonempty (RadialTerms x P.r 2 (P.M*P.M) (twoLeg θ x z i)) := by
  obtain ⟨a⟩ := h i.1 0 (by decide)
  obtain ⟨b⟩ := h i.2 1 le_rfl
  exact ⟨a.product b⟩

theorem fourSeries (h : SmallModes P θ x z) (i : FourLeg) :
    Series (fast L H (rad_pos P)) x (2/π*(P.M^4)) (fourLeg θ x z i) := by
  obtain ⟨a⟩ := twoTerms θ x h i.1
  obtain ⟨b⟩ := twoTerms θ x h i.2
  have c : RadialTerms x P.r 0 (P.M*P.M*(P.M*P.M))
      (star (twoLeg θ x z i.1) * twoLeg θ x z i.2) := a.adj.product b
  refine ((RadialTerms.series P.pos c).smul (intensity none z:ℂ)).mono ?_
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (intensity_nn ..)]
  exact (mul_le_mul_of_nonneg_right (intensity_le ..)
    (mul_self_nonneg _)).trans_eq (by ring)

theorem blockSeries :
    ∃ P : Envelope, ∀ (L H : ℕ) [NeZero L] [NeZero H] (θ : Twist) (x : Cell L H)
        (i : FourLeg), Series (fast L H (rad_pos P)) x (π*(2/π*(P.M^4))) (block θ x i) := by
  obtain ⟨B,_,hB⟩ := cellBound_exists
  obtain ⟨P,hP⟩ := edge_decay B
  exact ⟨P,fun _ _ _ _ θ x i => integral_series (fourLeg_cont θ x i)
    fun z hz => fourSeries θ x (hP θ x z (hB z hz)) i⟩

end MetricPath
end FCI.Box
