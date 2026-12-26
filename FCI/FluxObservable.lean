module

public import FCI.FluxCoordinates

/-!
# From compressed curvature to the equal-weight Hall observable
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
variable {Y₁ Y₂ : Terms L H}

open Berry Matrix
variable {S : Family L H} {Z : Operators L H}

open scoped InnerProductSpace
omit [NeZero L] [NeZero H]

theorem trace_three (ht : finrank ℂ V = 3) : tr3 V.starProjection = 1 := by
  have he : tr3 V.starProjection = mean3 V 1 := by
    change _ = tr3 (V.starProjection*1)
    rw [mul_one]
  rw [he,mean3_sum]
  have hi (i) : ⟪((stdOrthonormalBasis ℂ V) i).val,
      (1 : EndC L H) ((stdOrthonormalBasis ℂ V) i).val⟫_ℂ = 1 := by
    rw [one_apply_eq_self,inner_self_eq_norm_sq_to_K]
    have hn : ‖((stdOrthonormalBasis ℂ V) i).val‖ = 1 := (stdOrthonormalBasis ℂ V).norm_eq_one _
    rw [hn]
    simp
  simp only [hi,sum_const,card_univ,Fintype.card_fin,ht]
  norm_num

theorem trace_compression (ht : finrank ℂ V = 3) (A : EndC L H) (z : ℂ) :
    ‖tr3 (V.starProjection*A)-z‖ ≤ ‖V.starProjection*A*V.starProjection-z • V.starProjection‖ := by
  have he := tr3_norm ht (V.starProjection*A*V.starProjection-z • V.starProjection)
  rw [mul_sub,mul_smul_comm,projection_sq,← mul_assoc,← mul_assoc,projection_sq,map_sub,
    cyclic (V.starProjection*A),← mul_assoc,projection_sq,map_smul,smul_eq_mul,trace_three ht,mul_one] at he
  exact he

def unitHall := 2*(π:ℂ)/Complex.I

def rotation (S : Family L H) (t : Twist) :=
  bracket (act (Berry.D dx S t)) (act (Berry.D dy S t))

theorem rotation_eq (S : Family L H) (t : Twist) :
    equalHall S t = unitHall * tr3 (field S t * rotation S t) := by
  rw [field,rotation,bracket,← act_mul,← act_mul,← map_sub,← act_mul,act_trace,
    equalHall,curvature,unitHall]
  push_cast
  ring

theorem unit_norm : ‖unitHall‖ ≤ 8 := by
  rw [unitHall,norm_div,Complex.norm_I,div_one,norm_mul,Complex.norm_ofNat,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos pi_pos]
  linarith only [pi_lt_four]

end Flux
end FCI.Box
