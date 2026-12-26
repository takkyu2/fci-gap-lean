module

public import FCI.ChargeSeam

/-!
# Exact signed crossings and a cocycle on short triangles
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

def jump (x y : Cell L H) : Site := (axisJump x.1 y.1,axisJump x.2 y.2)

theorem axis_lift {m : ℕ} (i j : Fin m) {u : ℤ} (hu : 2*u.natAbs < m)
    (h : (m:ℤ) ∣ -↑i.val+↑j.val-u) :
    (m:ℤ)*axisJump i j = -↑i.val+↑j.val-u := by
  obtain ⟨k,hk⟩ := h
  have h₁ : -1 ≤ k := by
    by_contra! hh
    have ht := mul_le_mul_of_nonneg_left (show k ≤ -2 by omega) (Int.natCast_nonneg m)
    omega
  have h₂ : k ≤ 1 := by
    by_contra! hh
    have ht := mul_le_mul_of_nonneg_left (show 2 ≤ k by omega) (Int.natCast_nonneg m)
    omega
  have hh : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  rcases hh with rfl|rfl|rfl <;> simp only [mul_neg,mul_one,mul_zero] at hk <;>
    unfold axisJump <;> split_ifs <;> simp only [mul_neg,mul_one,mul_zero] <;> omega

theorem lift_jump (he : cellOf L H u = y-x) (hL : 2*‖Z u‖ < L) (hH : 2*‖Z u‖ < H) :
    turn L H (jump x y) = -loc x+loc y-u := by
  have hh : cellOf L H (-loc x+loc y-u) = 0 := by
    rw [map_sub,map_add,map_neg,cellOf_loc,cellOf_loc,he]
    abel
  obtain ⟨j,hj⟩ := resolve_eq hh
  rw [show loc (0 : Cell L H) = 0 by simp [loc],zero_add] at hj
  have h₁ : 2*u.1.natAbs < L := by
    exact_mod_cast (show 2*(u.1.natAbs:ℝ) < L by linarith [(component_bound u).1])
  have h₂ : 2*u.2.natAbs < H := by
    exact_mod_cast (show 2*(u.2.natAbs:ℝ) < H by linarith [(component_bound u).2])
  exact Prod.ext (axis_lift x.1 y.1 h₁ ⟨j.1,(congrArg Prod.fst hj).symm⟩)
    (axis_lift x.2 y.2 h₂ ⟨j.2,(congrArg Prod.snd hj).symm⟩)

theorem jump_add (x y z : Cell L H) (hs : 2*(sep x y+sep y z) < (min L H:ℕ)) :
    jump x z = jump x y + jump y z := by
  let a := short (y-x)
  let b := short (z-y)
  have hL := hs.trans_le (Nat.cast_le.mpr (min_le_left ..))
  have hH := hs.trans_le (Nat.cast_le.mpr (min_le_right ..))
  have ha : ‖Z a‖ = sep x y := rfl
  have hb : ‖Z b‖ = sep y z := rfl
  have hc : ‖Z (a+b)‖ ≤ sep x y+sep y z := by rw [Z_add]; exact norm_add_le ..
  have h₁ := lift_jump (x := x) (y := y) (u := a) (short_projects _)
    (by linarith [sep_nn y z]) (by linarith [sep_nn y z])
  have h₂ := lift_jump (x := y) (y := z) (u := b) (short_projects _)
    (by linarith [sep_nn x y]) (by linarith [sep_nn x y])
  have h₃ := lift_jump (x := x) (y := z) (u := a+b)
    (by rw [map_add,show cellOf L H a = _ from short_projects _,show cellOf L H b = _ from short_projects _]; abel)
    (by linarith) (by linarith)
  have he : turn L H (jump x z) = turn L H (jump x y)+turn L H (jump y z) := by
    rw [h₁,h₂,h₃]; abel
  apply Prod.ext
  · apply mul_left_cancel₀ (show (L:ℤ) ≠ 0 by exact_mod_cast NeZero.ne L)
    rw [Prod.fst_add,mul_add]
    exact congrArg Prod.fst he
  · apply mul_left_cancel₀ (show (H:ℤ) ≠ 0 by exact_mod_cast NeZero.ne H)
    rw [Prod.snd_add,mul_add]
    exact congrArg Prod.snd he

end Flux
end FCI.Box
