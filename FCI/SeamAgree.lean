module

public import FCI.SeamCAR

/-!
# Relative phase from the integer charge grade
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


variable {S : Finset (Orb (Cell L H))} {q : ℤ} {T : Op (Orb (Cell L H))}

omit [NeZero L] [NeZero H] in
theorem relative_wire (hw : ∀ i ∈ S, wire x i.1 t = cis s * wire y i.1 t) (h : Body S q T) :
    Flow.pull (seamUnit x t) (boundedOp T) =
      cis ((q:ℝ)*s) • Flow.pull (seamUnit y t) (boundedOp T) := by
  induction h with
  | zero =>
    change Flow.pull _ 0 = _ • Flow.pull _ 0
    rw [map_zero,map_zero,smul_zero]
  | one =>
    change Flow.pull _ 1 = _ • Flow.pull _ 1
    rw [seam_one,seam_one,Int.cast_zero,zero_mul,cis_zero,one_smul]
  | @lower i hi =>
    rw [seam_ann,seam_ann,hw i hi,Int.cast_one,one_mul,mul_smul]
  | @raise i hi =>
    rw [seam_create,seam_create,hw i hi,Int.cast_neg,Int.cast_one,neg_one_mul,
      cis_neg,map_mul,mul_smul]
  | @smul a T c _ ih =>
    change Flow.pull _ (c • boundedOp T) = _ • Flow.pull _ (c • boundedOp T)
    rw [map_smul,map_smul,ih,smul_comm]
  | @add a T U _ _ ih ik =>
    change Flow.pull _ (boundedOp T + boundedOp U) = _ • Flow.pull _ (boundedOp T + boundedOp U)
    rw [map_add,map_add,ih,ik,smul_add]
  | @comp a b T U _ _ ih ik =>
    change Flow.pull _ (boundedOp T * boundedOp U) = _ • Flow.pull _ (boundedOp T * boundedOp U)
    rw [pull_mul (seam_unit x t),pull_mul (seam_unit y t),ih,ik,Int.cast_add,add_mul,
      cis_add,smul_mul_assoc,mul_smul_comm,mul_smul]

theorem wire_triangle (x y z : Cell L H) (t : Twist)
    (hs : 2*(sep x y + sep y z) < (min L H:ℕ)) :
    wire x z t = cis (angle x y t) * wire y z t := by
  have hi := jump_add x y z hs
  have ha := congrArg Prod.fst hi
  have hb := congrArg Prod.snd hi
  simp only [jump,Prod.fst_add,Prod.snd_add] at ha hb
  rw [wire,wire,← cis_add]
  congr 1
  simp only [angle,ha,hb,Int.cast_add]
  ring

theorem seam_agree (hs : 2*(sep x y+r) < (min L H:ℕ)) (ha : Disk y r A) (t : Twist) :
    phased seamUnit y A t = phased seamUnit x A t := by
  have hw (i) (hi : i ∈ sites (inside y r)) :
      wire x i.1 t = cis (angle x y t) * wire y i.1 t :=
    wire_triangle _ _ _ _ (by linarith [(mem_filter.mp (mem_product.mp hi).1).2])
  have he := relative_wire hw (show Body _ 0 A.toLinearMap from ha)
  rw [Int.cast_zero,zero_mul,cis_zero,one_smul] at he
  exact he.symm

end Flux
end FCI.Box
