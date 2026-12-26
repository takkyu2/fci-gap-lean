module

public import FCI.CurrentTrace

/-!
# Uniform quadratic adiabatic error for the equal mixture
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
namespace FCI.Box
open Cooling Fock Screen Flow Flow.Resolution
namespace Flux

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
    tr3 (Switch.response K A B P η) - unitHall * tr3 (P*bracket X Y) =
      -(unitHall * ((η^2:ℝ) • tr3 (P*bracket A (Switch.square w K G)))) := by
  dsimp only
  rw [trace_response w g he hz,← mul_sub,← trace_squeeze V (bracket X Y),
    ← map_sub,curvature_diff w g hv hu hz,map_sub,map_neg,trace_action g,
    highPass_bracket w g,← Complex.coe_smul,map_smul,map_sub,trace_bracket_zero,
    sub_zero,neg_zero,zero_sub,trace_squeeze,Complex.coe_smul,mul_neg]

theorem trace_slow (he : 0 < η) (hs : η ≤ Switch.small w)
    (ht : finrank ℂ V = 3) (h : Switch.Growth w.κ K A B C)
    (hv : Variation K V.starProjection A X) (hu : Variation K V.starProjection B Y) :
    ‖tr3 (Switch.response K A B V.starProjection η) -
      unitHall * tr3 (V.starProjection*bracket X Y)‖ ≤ 16*C*w.mass^4*η^2 := by
  obtain ⟨G,hg⟩ := Switch.solve w g.self he hs B
  rw [trace_difference w g he hv hu hg,norm_neg,norm_mul,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg (sq_nonneg η)]
  exact (mul_le_mul unit_norm (mul_le_mul_of_nonneg_left ((tr3_norm ht _).trans
    (remainder_bound w g.self he hs h hg)) (sq_nonneg _)) (by positivity)
    (by norm_num)).trans_eq (by ring)

end Flux
end FCI.Box
