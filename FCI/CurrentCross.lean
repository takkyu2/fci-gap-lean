module

public import FCI.CurrentEdge
public import FCI.TailCenter

/-!
# Separation of two active current terms controls distance from their crossing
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

theorem cross_lift (hx : Edge D x.1) (hy : Edge D y.2) :
    sep (0 : Cell L H) (x.1,y.2) ≤ 4*D := by
  obtain ⟨k,hk,hs⟩ := hx
  obtain ⟨l,hl,ht⟩ := hy
  refine (sep_le (u := (k,l)) (by rw [sub_zero]; exact Prod.ext hk hl)).trans
    ((norm_radius _).trans ?_)
  simp only [Harmonic.radius, Nat.cast_add]
  linarith

theorem cross_leg_x (x y : Cell L H) : sep (x.1,y.2) x ≤ 2 * sep x y := by
  have hp : ((short (x-y)).2 : Fin H) = x.2-y.2 := congrArg Prod.snd (short_projects (x-y))
  apply (sep_le (u := (0,(short (x-y)).2)) (by
    apply Prod.ext
    · change ((0:ℤ):Fin L) = x.1 - x.1
      simp
    · exact hp)).trans
  apply (norm_radius _).trans
  rw [sep_symm x y]
  simpa only [sep,Harmonic.radius,Int.natAbs_zero,zero_add] using
    mul_le_mul_of_nonneg_left (component_bound (short (x-y))).2 (show (0:ℝ) ≤ 2 by norm_num)

theorem cross_leg_y (x y : Cell L H) : sep (x.1,y.2) y ≤ 2 * sep x y := by
  have hp : ((short (y-x)).1 : Fin L) = y.1-x.1 := congrArg Prod.fst (short_projects (y-x))
  apply (sep_le (u := ((short (y-x)).1,0)) (by
    apply Prod.ext
    · exact hp
    · change ((0:ℤ):Fin H) = y.2 - y.2
      simp)).trans
  apply (norm_radius _).trans
  simpa only [sep,Harmonic.radius,Int.natAbs_zero,add_zero] using
    mul_le_mul_of_nonneg_left (component_bound (short (y-x))).1 (show (0:ℝ) ≤ 2 by norm_num)

theorem cross_root (hx : Edge D x.1) (hy : Edge D y.2) (hD : 0 ≤ D) :
    rootDist 0 x + rootDist 0 y ≤ 4*√D + 4*√(sep x y / 2) := by
  have hc := cross_lift hx hy
  have hi := div_nonneg (sep_nn x y) (show (0:ℝ) ≤ 2 by norm_num)
  have one (z : Cell L H) (hz : sep (x.1,y.2) z ≤ 2 * sep x y) :
      rootDist 0 z ≤ 2*√D + 2*√(sep x y / 2) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [rootDist_sq]
    refine (sep_tri (0:Cell L H) (x.1,y.2) z).trans ?_
    nlinarith [sq_sqrt hD,sq_sqrt hi,mul_nonneg (sqrt_nonneg D) (sqrt_nonneg (sep x y /2))]
  linarith only [one x (cross_leg_x x y), one y (cross_leg_y x y)]

end Flux
end FCI.Box
