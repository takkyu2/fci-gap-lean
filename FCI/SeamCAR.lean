module

public import FCI.SeamAngle

/-!
# The change of seam on the physical CAR algebra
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

open Berry
variable {f g : Config L H → ℂ}

omit [NeZero L] [NeZero H]

variable {S : Finset (Orb (Cell L H))} {q : ℤ} {T : Op (Orb (Cell L H))}

theorem wire_same (x : Cell L H) (t : Twist) : wire x x t = 1 := by
  simp [wire,angle,jump_self]

theorem seam_ann (x : Cell L H) (t : Twist) (i : Orb (Cell L H)) :
    Flow.pull (seamUnit x t) (boundedOp (ann i)) = wire x i.1 t • boundedOp (ann i) := by
  have he : boundedOp (ann i) * seamUnit x t =
      seamUnit x t * (wire x i.1 t • boundedOp (ann i)) := by
    apply ContinuousLinearMap.ext
    intro v
    apply PiLp.ext
    intro s
    rw [seam_eq]
    change ann i (diagOp _ v) s = diagOp _ (wire x i.1 t • ann i v) s
    rw [diag_apply,PiLp.smul_apply,smul_eq_mul,ann_at,ann_at]
    by_cases hi : i ∈ s
    · simp [hi]
    rw [ite_eq_right hi,ite_eq_right hi,diag_apply,phaseSum,sum_insert hi,cis_add,wire,phaseSum]
    ring
  rw [Flow.pull_apply,mul_assoc,he,← mul_assoc,(seam_unit x t).1,one_mul]

theorem seam_create (x : Cell L H) (t : Twist) (i : Orb (Cell L H)) :
    Flow.pull (seamUnit x t) (boundedOp (create i)) =
      conj (wire x i.1 t) • boundedOp (create i) := by
  have h := congrArg star (seam_ann x t i)
  rw [pull_star,Motion.bAdj,ann_adj,star_smul,Motion.bAdj,ann_adj] at h
  exact h

theorem seam_one (x : Cell L H) (t : Twist) :
    Flow.pull (seamUnit x t) 1 = 1 := by
  rw [Flow.pull_apply,mul_one]
  exact (seam_unit x t).1

theorem seam_body (x : Cell L H) (t : Twist) (h : Body S q T) :
    Supported S q (Flow.pull (seamUnit x t) (boundedOp T)) := by
  induction h with
  | zero =>
    change Supported _ _ (Flow.pull _ 0)
    rw [map_zero]; exact .zero _ _
  | one =>
    change Supported _ _ (Flow.pull _ 1)
    rw [seam_one]; exact .one _
  | lower hi =>
    rw [seam_ann]
    apply Supported.smul; exact Body.lower hi
  | raise hi =>
    rw [seam_create]
    apply Supported.smul; exact Body.raise hi
  | @smul a T c _ ih =>
    change Supported _ _ (Flow.pull _ (c • boundedOp T))
    rw [map_smul]; exact ih.smul _
  | @add a T U _ _ ih ik =>
    change Supported _ _ (Flow.pull _ (boundedOp T + boundedOp U))
    rw [map_add]; exact ih.add ik
  | @comp a b T U _ _ ih ik =>
    change Supported _ _ (Flow.pull _ (boundedOp T * boundedOp U))
    rw [pull_mul (seam_unit x t)]
    exact ih.mul ik

end Flux
end FCI.Box
