module

public import FCI.SwitchRate
public import FCI.ChargeResponse

/-!
# The two exact cancellations for the equally weighted band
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

theorem trace_bracket_zero (A B : EndC L H) : tr3 (bracket A B) = 0 := by
  rw [bracket,map_sub,cyclic,sub_self]

theorem trace_squeeze (V : Submodule ℂ (Space L H)) (A : EndC L H) :
    tr3 (V.starProjection*A*V.starProjection) = tr3 (V.starProjection*A) := by
  rw [cyclic,← mul_assoc,projection_sq]

include g

theorem trace_action (A : EndC L H) :
    tr3 (V.starProjection*adjointAction K A*V.starProjection) = 0 := by
  rw [trace_squeeze,action,mul_sub,map_sub,← mul_assoc,g.comm.eq,mul_assoc,cyclic K,mul_assoc,sub_self]

theorem trace_pair (he : 0 < η) (A B : EndC L H) :
    let P := V.starProjection
    tr3 (P*bracket A (laplace K B η)*P) =
      tr3 (P*bracket (highPass w K A) (laplace K (highPass w K B) η)*P) := by
  dsimp only
  rw [← sub_eq_zero,← map_sub,internal_pair w g he,trace_bracket_zero]

theorem trace_response (he : 0 < η) (hz : Solves w K B G η) (A : EndC L H) :
    let P := V.starProjection
    tr3 (Switch.response K A B P η) = unitHall * tr3 (P*bracket (highPass w K A) G*P) := by
  dsimp only
  have hi : 2*(η:ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr he.ne')
  have hu : tr3 (V.starProjection*raw K A B η*V.starProjection) =
      tr3 (V.starProjection*raw K (highPass w K A) (highPass w K B) η*V.starProjection) := by
    simp only [raw,mul_sub,sub_mul,map_sub]
    rw [trace_pair w g he A B,trace_pair w g he B A]
  rw [hall_factor,map_smul,map_smul,hu,even_bracket w g he (Switch.residual w g hz),map_sub,
    map_smul,map_smul,trace_action g,smul_zero,sub_zero,inv_smul_smul₀ hi,smul_eq_mul]

end Flux
end FCI.Box
