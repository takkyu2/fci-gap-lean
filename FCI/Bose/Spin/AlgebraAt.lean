module

public import FCI.Bose.Spin.SeamCurrent

/-!
# Neutral disk algebra and the physical twist rule
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Box Fock Cooling Screen Flow Flow.Resolution
open Box.Flux (Field Along Axis cell_bound phased Budget Terms total sum_bound total_bracket
    Square act field act_apply act_mul act_matrix field_along op_along along_variation
    Approximation approx_variation bracket_size curvature_scale propagation propagation_anti
    Control controls error_drop)
namespace Response
open Box.Flux (wire angle jump wire_triangle wire_same phaseSum seam_eq seam_unit seam_zero seam_one
    diagOp diag_apply gate gate_skew gate_norm phased_local phased_derivative seam_total wireFlow
    gate_bound seam_norm total_smooth total_turn)

section
variable {L H : ℕ} [NeZero L] [NeZero H] {r R ρ δ η m b M ε : ℝ}
    {A B C D K J U : EndC L H} {x y : Cell L H} {V : Submodule ℂ (Space L H)}
    {n : ℕ} {t : Twist}
variable {X Y P G : EndC L H} {d : Twist} {c s : ℝ}
variable {F Q : Field L H} {W : Cell L H → Field L H}

open _root_.FCI.Frame
open scoped Fin.CommRing ComplexConjugate
variable {z : Cell L H} {u v : Site}

variable {D₀ : ℝ} {Y₁ Y₂ : Terms L H}


theorem algebra_spin (h : A ∈ algebraAt x r) : A ∈ spinSpace (sites (inside x r)) := by
  refine adjoin_local ?_ h
  rintro B ⟨i,z,hz,hx,hb⟩
  have he : cellOf L H z = i.1-x := by rw [hx,add_sub_cancel_left]; rfl
  have hs : i ∈ sites (inside x r) :=
    mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,(sep_le he).trans hz⟩,mem_univ _⟩
  rcases hb with rfl|rfl
  · exact spin_lower hs
  · exact spin_raise hs

theorem inside_lift {i : Orb (Cell L H)} (hi : i ∈ sites (inside x r)) :
    ∃ z : Site, ‖Z z‖ ≤ r ∧ i.1 = x+((z.1:Fin L),(z.2:Fin H)) := by
  refine ⟨short (i.1-x),(mem_filter.mp (mem_product.mp hi).1).2,?_⟩
  change i.1 = x + cellOf L H (short (i.1-x))
  rw [short_projects,add_sub_cancel]

theorem body_mem {q : ℤ} {T : Op (Orb (Cell L H))} (h : Body (sites (inside x r)) q T) :
    boundedOp T ∈ algebraAt x r := by
  induction h with
  | zero => exact (algebraAt x r).zero_mem
  | one => exact (algebraAt x r).one_mem
  | @lower i hi =>
    obtain ⟨u,hu,he⟩ := inside_lift hi
    exact Algebra.subset_adjoin ⟨i,u,hu,he,Or.inl rfl⟩
  | @raise i hi =>
    obtain ⟨u,hu,he⟩ := inside_lift hi
    exact Algebra.subset_adjoin ⟨i,u,hu,he,Or.inr rfl⟩
  | smul c _ ih => exact (algebraAt x r).smul_mem ih c
  | add _ _ ih ik => exact (algebraAt x r).add_mem ih ik
  | comp _ _ ih ik => exact (algebraAt x r).mul_mem ih ik

theorem disk_iff : Disk x r A ↔ Conserves A.toLinearMap ∧ A ∈ algebraAt x r := by
  constructor
  · exact fun h => ⟨Supported.conserves h,body_mem (show Body (sites (inside x r))
      0 A.toLinearMap from h)⟩
  rintro ⟨hc,ha⟩
  obtain ⟨B,hb,he⟩ := neutral_part (algebra_spin ha)
  rwa [← recover_neutral hc (hb.mono (subset_univ _)) he]
end

end Response

end FCI.Bose.Spin
