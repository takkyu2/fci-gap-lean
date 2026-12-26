module

public import FCI.FluxDisk

/-!
# A trace estimate that only sees the dimension of the occupied space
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

omit [NeZero L] [NeZero H]

def tr3 : EndC L H →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun A := (3:ℂ)⁻¹ * LinearMap.trace ℂ (Space L H) A.toLinearMap
    map_add' := fun A B => by
      change _ * (LinearMap.trace ℂ (Space L H)) (A.toLinearMap+B.toLinearMap) = _
      rw [map_add,mul_add]
    map_smul' := fun z A => by
      change _ * (LinearMap.trace ℂ (Space L H)) (z • A.toLinearMap) = z * _
      rw [map_smul,smul_eq_mul]
      ring }

theorem tr3_apply (A : EndC L H) :
    tr3 A = (3:ℂ)⁻¹ * LinearMap.trace ℂ (Space L H) A.toLinearMap := rfl

theorem cyclic (A B : EndC L H) : tr3 (A*B) = tr3 (B*A) := by
  rw [tr3_apply,tr3_apply]
  exact congrArg ((3:ℂ)⁻¹ * ·) (LinearMap.trace_comp_comm' B.toLinearMap A.toLinearMap)

theorem trace_move (D K A : EndC L H) : tr3 (bracket D K * A) = tr3 (K * bracket A D) := by
  rw [bracket,bracket,sub_mul,mul_sub,map_sub,map_sub,mul_assoc,cyclic D,← mul_assoc,← mul_assoc]

theorem tr3_norm (h : finrank ℂ V = 3) (A : EndC L H) :
    ‖tr3 (V.starProjection*A)‖ ≤ ‖A‖ := mean3_bound h A

theorem tangent_norm (h : finrank ℂ V = 3)
    (ht : D*V.starProjection + V.starProjection*D = D) (A : EndC L H) :
    ‖tr3 (D*A)‖ ≤ 2*‖D‖*‖A‖ := by
  have he : tr3 (D*A) = tr3 (V.starProjection*(A*D)) + tr3 (V.starProjection*(D*A)) := by
    conv_lhs => rw [← ht,add_mul,map_add,mul_assoc,cyclic D,mul_assoc,mul_assoc]
  rw [he]
  exact (norm_add_le ..).trans ((add_le_add ((tr3_norm h _).trans (norm_mul_le ..))
    ((tr3_norm h _).trans (norm_mul_le ..))).trans_eq (by ring))

end Flux
end FCI.Box
