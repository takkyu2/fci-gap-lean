module

public import FCI.CurrentGate

/-!
# A finite-range current has a center near its own seam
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

def Edge {n : ℕ} [NeZero n] (D : ℝ) (i : Fin n) : Prop :=
  ∃ k : ℤ, (k:Fin n) = i ∧ (k.natAbs:ℝ) ≤ D

theorem jumped {n : ℕ} [NeZero n] (i j : Fin n) {k : ℤ} (hk : (k.natAbs:ℝ) ≤ D)
    (hl : (n:ℤ)*axisJump i j = -(i.val:ℤ)+j.val-k) (hi : axisJump i j ≠ 0) : Edge D i := by
  unfold axisJump at hl hi
  split_ifs at hi hl
  · rw [mul_one] at hl
    exact ⟨i.val,by simp,le_trans (Nat.cast_le.mpr (by omega : (i.val:ℤ).natAbs ≤ k.natAbs)) hk⟩
  · rw [mul_neg,mul_one] at hl
    exact ⟨(i.val:ℤ)-n,by simp,le_trans
      (Nat.cast_le.mpr (by omega : ((i.val:ℤ)-n).natAbs ≤ k.natAbs)) hk⟩
  exact (hi rfl).elim

theorem crossed (hD : 2*D < (min L H:ℕ)) (hs : sep x y ≤ D) :
    (axisJump x.1 y.1 ≠ 0 → Edge D x.1) ∧ (axisJump x.2 y.2 ≠ 0 → Edge D x.2) := by
  have h₁ := hD.trans_le (Nat.cast_le.mpr (min_le_left ..))
  have h₂ := hD.trans_le (Nat.cast_le.mpr (min_le_right ..))
  unfold sep at hs
  have hh := lift_jump (x := x) (y := y) (u := short (y-x)) (short_projects _)
    (by linarith) (by linarith)
  have hb := component_bound (short (y-x))
  exact ⟨jumped x.1 y.1 (hb.1.trans hs) (congrArg Prod.fst hh),
    jumped x.2 y.2 (hb.2.trans hs) (congrArg Prod.snd hh)⟩

theorem active (ha : Disk x D A) (hd : bracket (gate x d) A ≠ 0) :
    ∃ y : Cell L H, sep x y ≤ D ∧ angle x y d ≠ 0 := by
  by_contra! hx
  apply hd
  rw [local_gate ha]
  refine sum_eq_zero fun i hi => ?_
  have hu := hx i.1 (mem_filter.mp (mem_product.mp hi).1).2
  simp [gatePart,hu,bracket]

theorem active_x (ha : Disk x D A) (hD : 2*D < (min L H:ℕ)) (hd : bracket (gate x dx) A ≠ 0) :
    Edge D x.1 := by
  obtain ⟨y,hy,he⟩ := active ha hd
  exact (crossed hD hy).1 (fun h => he (by simp [angle,dx,h]))

theorem active_y (ha : Disk x D A) (hD : 2*D < (min L H:ℕ)) (hd : bracket (gate x dy) A ≠ 0) :
    Edge D x.2 := by
  obtain ⟨y,hy,he⟩ := active ha hd
  exact (crossed hD hy).2 (fun h => he (by simp [angle,dy,h]))

end Flux
end FCI.Box
