module

public import FCI.SeamLift

/-!
# Diagonal maps in the Fock occupation basis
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

open Matrix Berry
variable {f g : Config L H → ℂ}

omit [NeZero L] [NeZero H]

def diagOp (f : Config L H → ℂ) : EndC L H := act (Matrix.diagonal f)

theorem diag_apply (f : Config L H → ℂ) (v : Space L H) (s : Config L H) :
    diagOp f v s = f s * v s := by
  change ((Matrix.toLpLin 2 2 (Matrix.diagonal f)) v) s = _
  rw [Matrix.toLpLin_apply]
  exact Matrix.mulVec_diagonal _ _ _

theorem act_star (A : Square L H) : star (act A) = act Aᴴ := by
  apply ContinuousLinearMap.coe_injective
  rw [ContinuousLinearMap.star_eq_adjoint,← ContinuousLinearMap.adjoint_toLinearMap,
    act_apply,act_apply]
  exact (Matrix.toEuclideanLin_conjTranspose_eq_adjoint A).symm

theorem diag_star (f : Config L H → ℂ) : star (diagOp f) = diagOp (fun s => conj (f s)) := by
  rw [diagOp,diagOp,act_star]
  congr 1
  ext i j : 1
  by_cases h : i = j
  · subst j; simp
  simp [h,Ne.symm h]

theorem diag_mul (f g : Config L H → ℂ) :
    diagOp f * diagOp g = diagOp (fun s => f s * g s) := by
  rw [diagOp,diagOp,← act_mul,diagonal_mul_diagonal]
  rfl

theorem diag_one : diagOp (fun _ : Config L H => 1) = 1 := by
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro s
  rw [diag_apply,one_apply_eq_self,one_mul]

theorem diag_bound (hm : 0 ≤ M) (hf : ∀ s, ‖f s‖ ≤ M) : ‖diagOp f‖ ≤ M := by
  apply ContinuousLinearMap.opNorm_le_bound _ hm
  intro v
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,mul_sum]
  refine sum_le_sum fun s _ => ?_
  rw [diag_apply,norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hf s) _) (sq_nonneg _)

theorem diag_unit (hf : ∀ s, ‖f s‖ = 1) : diagOp f ∈ _root_.unitary (EndC L H) := by
  have he (s) : conj (f s)*f s = 1 := by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hf]; simp
  constructor
  · rw [diag_star,diag_mul,funext he,diag_one]
  · rw [diag_star,diag_mul,show (fun s => f s*conj (f s)) = fun _ => (1:ℂ) from
      funext fun s => (mul_comm ..).trans (he s),diag_one]

end Flux
end FCI.Box
