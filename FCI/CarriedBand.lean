module

public import FCI.SubspaceBand
public import FCI.FlowCharge

/-!
# Transport of the variational estimates back to the physical Hilbert space
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Flow
open Cooling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {A B H K U : Obs E} {s t : ℝ}

open Module Level Filtering
variable {V T : Submodule ℂ E} {a η Δ : ℝ} {W : Obs E} {u : E}

theorem unit_inverse (hu : U ∈ unitary (Obs E)) (v : E) : U (star U v) = v := by
  rw [← mul_apply_eq_comp,show U*star U = 1 from hu.2,one_apply_eq_self]

theorem pull_centered (hu : U ∈ unitary (Obs E)) (A : Obs E) (a : ℝ) :
    pull U (centered A a) = centered (pull U A) a := by
  rw [centered,centered,map_sub,map_smul,show pull U 1 = 1 by rw [pull_apply,mul_one]; exact hu.1]

theorem carry_band (hu : U ∈ unitary (Obs E)) (ha : star A = A)
    (h : Band V (pull U A) η Δ) : Band (carried U V) A η Δ := by
  refine ⟨ha,fun v => ?_,?_,fun v hv => ?_⟩
  · simpa only [pull_val,unit_inverse hu,unit_vec (unit_star hu)] using h.lower (star U v)
  · rintro _ ⟨x,rfl⟩
    change Cooling.val A (U x.val) ≤ η*‖U x.val‖^2
    rw [unit_vec hu,← pull_val]
    exact h.upper x.val x.property
  · simpa only [pull_val,unit_inverse hu,unit_vec (unit_star hu)] using
      h.outside (star U v) (carried_ortho U hv)

theorem Floor.physical (b : Window Δ) (h : Floor V Δ H) (w : star W = W) (hu : u ∈ V)
    (he : 0 ≤ η) (hl : η ≤ Δ/8)
    (hy : ∀ t ∈ Set.Icc (0:ℝ) 1, Segment b V H W t → RelativeTo u H (piece b H W t W) η)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Band (carried (track b H W t) V)
      (centered (ramp H W t) (Cooling.val (rotate b H W t) u)) η (3*Δ/2-η) := by
  have ht' := track_unit b h.self w t
  apply carry_band ht' (centered_self (ramp_self h.self w t) _)
  rw [pull_centered ht']
  exact h.band (rotate_self b h.self w t) (h.continue_path b w hu he hl hy t ht).2.2

theorem Band.clusters (h : Band V A η Δ) (hv : V ≤ T) (hd : 3 < finrank ℂ T)
    (hr : finrank ℂ V = 3) :
    Cluster A.toLinearMap η (Δ-η) ∧ Cluster (E := ↥T) (compress T A.toLinearMap) η (Δ-η) :=
  ⟨h.cluster (hd.trans_le T.finrank_le) hr,h.restrict hv hd hr⟩

theorem Band.relax {a d : ℝ} (h : Band V A η Δ) (he : η ≤ a) (hd : d ≤ Δ) :
    Band V A a d := by
  refine ⟨h.self,fun v => ?_,fun v hv => ?_,fun v hv => ?_⟩
  · exact (mul_le_mul_of_nonneg_right (neg_le_neg he) (sq_nonneg _)).trans (h.lower v)
  · exact (h.upper v hv).trans (mul_le_mul_of_nonneg_right he (sq_nonneg _))
  · exact (mul_le_mul_of_nonneg_right hd (sq_nonneg _)).trans (h.outside v hv)

theorem Band.shift {c w D : ℝ} (h : Band V (centered K a) η Δ)
    (hl : |a-c| ≤ w) (hd : D + w ≤ Δ) : Band V (centered K c) (η+w) D := by
  have he (v : E) := mul_le_mul_of_nonneg_right (abs_le.mp hl).1 (sq_nonneg ‖v‖)
  have hi (v : E) := mul_le_mul_of_nonneg_right (abs_le.mp hl).2 (sq_nonneg ‖v‖)
  have hh : star K = K := by
    have heq := h.self
    rw [centered,star_sub,star_smul,star_one,Complex.star_def,Complex.conj_ofReal] at heq
    exact sub_left_inj.mp heq
  refine ⟨centered_self hh _,fun v => ?_,fun v hv => ?_,fun v hv => ?_⟩
  · have hj := h.lower v
    rw [centered_val] at hj ⊢
    linarith only [hj,he v]
  · have hj := h.upper v hv
    rw [centered_val] at hj ⊢
    linarith only [hj,hi v]
  · have hj := h.outside v hv
    rw [centered_val] at hj ⊢
    linarith only [hj,he v,mul_le_mul_of_nonneg_right hd (sq_nonneg ‖v‖)]

end FCI.Flow
