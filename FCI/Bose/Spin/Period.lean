module

public import FCI.Bose.Spin.SeamTerms
public import FCI.SeamBound

/-!
# From one twist cell to all twists under fixed geometric scales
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

omit [NeZero L] [NeZero H]

def Deviation (S : Family L H) (b : ℝ) (t : Twist) : Prop :=
  ‖Bose.equalHall S t-1/2‖ ≤ b ∧
  ‖unitHall • (field S t*Box.Flux.rotation S t*field S t)-(1/2:ℂ) • field S t‖ ≤ b

theorem deviation_period (hs : Smooth S) (hp : Function.Periodic S d) (b : ℝ) :
    Function.Periodic (Deviation S b) d := by
  have hh : Function.Periodic (field S) d := hp.comp act
  intro t
  simp only [Deviation,rotation_eq,hh t,rotation_periodic hs hp t]

theorem all_twists (h : Short.OccupiedPair N E S) (he : ∀ t ∈ Berry.cell, Deviation S b t) :
    ∀ t, Deviation S b t := by
  have hx : Function.Periodic S (2*π,0) := by
    intro t
    rw [show t+(2*π,0) = turnX t by ext <;> simp [turnX]]
    exact (h.2.2 t).1
  have hy : Function.Periodic S (0,2*π) := by
    intro t
    rw [show t+(0,2*π) = turnY t by ext <;> simp [turnY]]
    exact (h.2.2 t).2.1
  exact period_cell (deviation_period h.1 hx b) (deviation_period h.1 hy b) he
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

theorem control_deviation (h : Control δ r M ρ b a m n) (hK : (max L H:ℕ) ≤ κ*m) (hm : 1 ≤ m)
    (hd : 0 < δ) (hu : 0 ≤ M) (hℓ : 3*(ρ*m) ≤ ℓ) (hw : 2*(67*(ρ*m)) < (min L H:ℕ))
    (hs : Short.OccupiedPair N E S) (p : Bulk N E S hr M δ (exp (-b*m)) ℓ)
    (hy : Localized (ρ*m/16) ν Y₁) (he : hamiltonian E = total seamUnit Y₁)
    (hx : 16*(600*(Box.Flux.factor κ r ρ δ ν*m^4)^8*exp (-a*m)) ≤ η) :
    ∀ t, Deviation S η t := by
  have hv : 0 ≤ ν := (norm_nonneg _).trans (hy.norm 0)
  obtain ⟨hb,hc⟩ := cover h hK hm hd hr hv
  have hp := control_phase h p hℓ hu hd
  rw [he] at hp
  have hw' := seam_flat hy hp.radius hw hc
  have hi := current_cost hv hc
  have hz := pointwise p.smooth p.mean hp hw' hb (seam_current hy (Or.inl rfl) hi)
    (seam_current hy (Or.inr rfl) hi)
  exact all_twists hs (fun t ht => ⟨(hz t ht).1.trans hx,(hz t ht).2.trans hx⟩)
end

end Response

end FCI.Bose.Spin
