module

public import FCI.Bose.Spin.PairRate

/-!
# Cancellation of internal transitions and the second order equal-mixture bound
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
open Box.Flux (unitHall rotation_periodic period_cell factor cover current_cost Scope scope)
open Box.Flux (act_star axis_bound Edge crossed coneCost coneBase currentPiece piece_ne current_along
    cross_decay cross_sum orbit_cross crossCost extensive extensive_one extensive_card derivative
    actual actual_eq readout size_drop coherentCost coherent_pos simultaneous simultaneous_le unit_norm)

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


open Berry
variable {κ a ℓ ν : ℝ} {S : Family L H} {E : Operators L H} {N R₀ : ℕ} {hr : 0 < r}

open Radius
variable {D N₁ C : ℝ}

open Switch
omit [NeZero L] [NeZero H]
variable (w : Filtering.Window (δ/2)) (g : Gap V K c ε δ)

theorem trace_bracket_zero (A B : EndC L H) : tr2 (Resolution.bracket A B) = 0 := by
  rw [Resolution.bracket,map_sub,cyclic,sub_self]

theorem trace_squeeze (V : Submodule ℂ (Space L H)) (A : EndC L H) :
    tr2 (V.starProjection*A*V.starProjection) = tr2 (V.starProjection*A) := by
  rw [cyclic,← mul_assoc,projection_sq]

include g

theorem trace_action (A : EndC L H) :
    tr2 (V.starProjection*adjointAction K A*V.starProjection) = 0 := by
  rw [trace_squeeze,action,mul_sub,map_sub,← mul_assoc,g.comm.eq,mul_assoc,cyclic K,mul_assoc,sub_self]

theorem trace_pair (he : 0 < η) (A B : EndC L H) :
    let P := V.starProjection
    tr2 (P*Resolution.bracket A (laplace K B η)*P) =
      tr2 (P*Resolution.bracket (highPass w K A) (laplace K (highPass w K B) η)*P) := by
  dsimp only
  rw [← sub_eq_zero,← map_sub,internal_pair w g he,trace_bracket_zero]

theorem trace_response (he : 0 < η) (hz : Solves w K B G η) (A : EndC L H) :
    let P := V.starProjection
    tr2 (Switch.response K A B P η) = unitHall * tr2 (P*Resolution.bracket (highPass w K A) G*P) := by
  dsimp only
  have hi : 2*(η:ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr he.ne')
  have hu : tr2 (V.starProjection*raw K A B η*V.starProjection) =
      tr2 (V.starProjection*raw K (highPass w K A) (highPass w K B) η*V.starProjection) := by
    simp only [raw,mul_sub,sub_mul,map_sub]
    rw [trace_pair w g he A B,trace_pair w g he B A]
  rw [hall_factor,map_smul,map_smul,hu,even_bracket w g he (Switch.residual w g hz),map_sub,
    map_smul,map_smul,trace_action g,smul_zero,sub_zero,inv_smul_smul₀ hi,smul_eq_mul]
end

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


open Berry
variable {κ a ℓ ν : ℝ} {S : Family L H} {E : Operators L H} {N R₀ : ℕ} {hr : 0 < r}

open Radius
variable {D N₁ C : ℝ}

open Switch
omit [NeZero L] [NeZero H]
variable (w : Filtering.Window (δ/2)) (g : Gap V K c ε δ)

include g

theorem trace_difference (he : 0 < η)
    (hv : Variation K V.starProjection A X) (hu : Variation K V.starProjection B Y)
    (hz : Solves w K B G η) :
    let P := V.starProjection
    tr2 (Switch.response K A B P η) - unitHall * tr2 (P*Resolution.bracket X Y) =
      -(unitHall * ((η^2:ℝ) • tr2 (P*Resolution.bracket A (Switch.square w K G)))) := by
  dsimp only
  rw [trace_response w g he hz,← mul_sub,← trace_squeeze V (Resolution.bracket X Y),
    ← map_sub,curvature_diff w g hv hu hz,map_sub,map_neg,trace_action g,
    highPass_bracket w g,← Complex.coe_smul,map_smul,map_sub,trace_bracket_zero,
    sub_zero,neg_zero,zero_sub,trace_squeeze,Complex.coe_smul,mul_neg]

theorem trace_slow (he : 0 < η) (hs : η ≤ Switch.small w)
    (ht : finrank ℂ V = 2) (h : Switch.Growth w.κ K A B C)
    (hv : Variation K V.starProjection A X) (hu : Variation K V.starProjection B Y) :
    ‖tr2 (Switch.response K A B V.starProjection η) -
      unitHall * tr2 (V.starProjection*Resolution.bracket X Y)‖ ≤ 16*C*w.mass^4*η^2 := by
  obtain ⟨G,hg⟩ := Switch.solve w g.self he hs B
  rw [trace_difference w g he hv hu hg,norm_neg,norm_mul,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg (sq_nonneg η)]
  exact (mul_le_mul unit_norm (mul_le_mul_of_nonneg_left ((tr2_norm ht _).trans
    (remainder_bound w g.self he hs h hg)) (sq_nonneg _)) (by positivity)
    (by norm_num)).trans_eq (by ring)
end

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


open Berry
variable {κ a ℓ ν : ℝ} {S : Family L H} {E : Operators L H} {N R₀ : ℕ} {hr : 0 < r}

open Radius
variable {D N₁ C : ℝ}

open Switch
omit [NeZero L] [NeZero H]
variable (w : Filtering.Window (δ/2)) (g : Gap V K c ε δ)

theorem trace_fast (hh : star K = K) (he : Switch.small w ≤ η)
    (ht : finrank ℂ V = 2) (h : Switch.Growth w.κ K A B C) :
    ‖tr2 (Switch.response K A B V.starProjection η)-1/2‖ ≤
        rapid w.κ (Switch.small w) C * η^2 := by
  have hs := pair_rapid_bound hh (small_pos w) he h V
  apply le_trans _ hs
  have hp := tr2_norm ht (Switch.response K A B V.starProjection η - (1/2:ℂ) • V.starProjection)
  rw [mul_sub,mul_smul_comm,projection_sq,map_sub,map_smul,smul_eq_mul,trace_two ht,mul_one] at hp
  have hq : V.starProjection * Switch.response K A B V.starProjection η =
      Switch.response K A B V.starProjection η := by
    rw [hall_factor,mul_smul_comm,mul_smul_comm,← mul_assoc,← mul_assoc,projection_sq]
  rwa [hq] at hp

include g

theorem trace_all (he : 0 < η) (ht : finrank ℂ V = 2) (h : Switch.Growth w.κ K A B C)
    (hv : Variation K V.starProjection A X) (hu : Variation K V.starProjection B Y)
    (hd : ‖unitHall * tr2 (V.starProjection*Resolution.bracket X Y)-1/2‖ ≤ 1) :
    ‖tr2 (Switch.response K A B V.starProjection η) -
      unitHall * tr2 (V.starProjection*Resolution.bracket X Y)‖ ≤
      (Switch.factor w C + ((Switch.small w)^2)⁻¹)*η^2 := by
  have hs := small_pos w
  have hn := h.nonneg
  have hx := rapid_nn hs hn w.κ
  rw [Switch.factor,add_mul,add_mul]
  rcases le_total η (Switch.small w) with hη|hη
  · exact (trace_slow w g he hη ht h hv hu).trans (by
      apply le_add_of_le_of_nonneg _ (by positivity)
      exact le_add_of_nonneg_right (by positivity))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (1/2) _).trans (add_le_add ?_ ?_)
  · exact (trace_fast w g.self hη ht h).trans (le_add_of_nonneg_left (by positivity))
  rw [norm_sub_rev]
  refine hd.trans ?_
  rw [← div_eq_inv_mul,one_le_div (by positivity)]
  exact pow_le_pow_left₀ hs.le hη 2
end

end Response

end FCI.Bose.Spin
