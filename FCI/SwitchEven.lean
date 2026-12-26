module

public import FCI.SwitchJacobi

/-!
# The even resolvent on all transitions across the gap
-/

@[expose] public section
noncomputable section
open Real Finset Module MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Switch
open Cooling Level Flow Flow.Resolution Filtering


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {A B H K U : Obs E} {s t c a b M ε η δ : ℝ}
    {V W : Submodule ℂ E} {u v : E}

variable {α β ω γ ξ : ℝ} {X Y Z P Q : Obs E}

variable (w : Window (δ/2)) (g : Gap V H c ε δ)

def square (H A : Obs E) := transport w H (transport w H A)

def Solves (H B X : Obs E) (η : ℝ) : Prop :=
  X = square w H (B - η^2 • X)

theorem Solves.expand (h : Solves w H B X η) (hh : star H = H) :
    X = square w H B - η^2 • square w H X := by
  conv_lhs => rw [h]
  rw [square,transport_sub w hh,transport_scale,transport_sub w hh,transport_scale]
  rfl

theorem square_cost (hh : star H = H) (A : Obs E) :
    ‖square w H A‖ ≤ ‖A‖*w.mass^2 := by
  rw [square]
  exact (primitive_mass w hh _).trans
    ((mul_le_mul_of_nonneg_right (primitive_mass w hh _) w.mass_nn).trans_eq (by ring))

include g

theorem square_identity (A : Obs E) :
    adjointAction H (adjointAction H (square w H A)) =
      A-filtered w H A+adjointAction H (filtered w H (transport w H A)) := by
  have he (B : Obs E) : adjointAction H (transport w H B) = filtered w H B - B := by
    rw [action,← transport_comm w (half_pos g.positive) g.self B]
    abel
  rw [square,he,map_sub,he]
  abel

theorem residual (hx : Solves w H B X η) :
    Commute V.starProjection (highPass w H B - even H X η) := by
  let J := B - η^2 • X
  have hy : adjointAction H (adjointAction H X) =
      J - filtered w H J + adjointAction H (filtered w H (transport w H J)) :=
    (congrArg (fun D => adjointAction H (adjointAction H D)) hx).trans (square_identity w g J)
  have ht : highPass w H B - even H X η =
      filtered w H J - filtered w H B - adjointAction H (filtered w H (transport w H J)) := by
    rw [highPass,even,hy,← Complex.ofReal_pow,Complex.coe_smul]
    unfold J
    abel
  rw [ht,action]
  have h₁ := commute_filter w g (transport w H J)
  exact ((commute_filter w g J).sub_right (commute_filter w g B)).sub_right
    ((g.comm.mul_right h₁).sub_right (h₁.mul_right g.comm))

end FCI.Switch
