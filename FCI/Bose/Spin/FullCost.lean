module

public import FCI.Bose.Spin.CrossGrowth

/-!
# Physical current bounds on the spectral doublet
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

variable {Δ : ℝ} (w : Filtering.Window Δ)

theorem current_total (ht : Narrow N δ ε ℓ K V) (hK : (max L H:ℕ) ≤ κ*m)
    (hy : Localized D ν Y₁) (hd : D ≤ ℓ) :
    ‖∑ x, Y₁ x‖ ≤ extensive w κ ν * m^2 ∧
    ∃ z : ℂ, ‖V.starProjection * (∑ x, Y₁ x) * V.starProjection - z • V.starProjection‖ ≤
      ε * (extensive w κ ν * m^2) := by
  have hv := (norm_nonneg _).trans (hy.norm 0)
  have he := extensive_card w hv hK
  have hp := ht.gap.nn
  constructor
  · refine (norm_sum_le ..).trans ((sum_le_sum (fun x _ => hy.norm x)).trans ?_)
    simpa only [sum_const,nsmul_eq_mul,card_univ] using he
  refine ⟨tr2 (V.starProjection * ∑ x,Y₁ x),?_⟩
  rw [decompose]
  have hh (x : Cell L H) : ‖V.starProjection*Y₁ x*V.starProjection -
        tr2 (V.starProjection*Y₁ x) • V.starProjection‖ ≤ ε*ν :=
    (ht.local_bound x (Y₁ x) (Submodule.subset_span ⟨0,(hy.disk x).enlarge hd⟩)).trans
      (mul_le_mul_of_nonneg_left (hy.norm x) hp)
  refine (norm_sum_le ..).trans ((sum_le_sum (fun x _ => hh x)).trans ?_)
  rw [sum_const,nsmul_eq_mul,card_univ,mul_left_comm]
  exact mul_le_mul_of_nonneg_left he hp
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

variable {ζ : ℝ} (w : Filtering.Window (δ/2))

theorem Bulk.derivative_eq (p : Bulk N E S hr M δ ε ℓ)
    (he : hamiltonian E = total seamUnit Y₁) (d t : Twist) :
    derivative E d t = ∑ x, currentPiece Y₁ t d x := by
  have hf : Along (hamiltonian E) d t (derivative E d t) := op_along p.energy d t
  rw [he] at hf
  exact hf.unique (current_along ..)

theorem Bulk.currents (p : Bulk N E S hr M δ ε ℓ) (hu : 0 ≤ M) (hm : 1 ≤ m)
    (hK : (max L H:ℕ) ≤ κ*m) (hD : 1 ≤ D) (hc : 2*D < (min L H:ℕ)) (hd : D ≤ ℓ)
    (hy : Localized D ν Y₁) (he : hamiltonian E = total seamUnit Y₁)
    (ht : Narrow N δ ε ℓ (hamiltonian E t) V) :
    Switch.Currents w V (hamiltonian E t) (derivative E dx t) (derivative E dy t)
      ε (extensive w κ (196*D^2*ν) * m^2) (crossCost w D (196*D^2*ν) r M) := by
  have ha := current_local hy hD (Or.inl rfl) t
  have hb := current_local hy hD (Or.inr rfl) t
  have hh := extensive_one w ((norm_nonneg _).trans (ha.norm 0)) hm κ
  obtain ⟨hl,hx⟩ := current_total w ht hK ha hd
  obtain ⟨hr',hz⟩ := current_total w ht hK hb hd
  rw [p.derivative_eq he dx,p.derivative_eq he dy]
  exact ⟨hh.1,hh.2,hl,hr',hx,hz,current_growth w (p.budget t) hu (p.self t) hD hc hy t⟩
end

end Response

end FCI.Bose.Spin
