module

public import FCI.CurrentCone
public import FCI.CurrentSum
public import FCI.CurrentTerms
public import FCI.SwitchWeight

/-!
# Uniform time growth for the two physical seam currents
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

variable {Δ : ℝ} (w : Filtering.Window Δ)

def crossCost (D ν r M : ℝ) :=
  let l := Radius.exponent w.κ r (volumeSum (r/2)) M
  coneCost D ν r * exp (l*√D)^2 * rootVolume (l/4) 0 ^ 2

theorem current_growth (h : Distributed (Scale.linear L H hr) M K) (hm : 0 ≤ M)
    (hk : star K = K) (hD : 1 ≤ D) (hc : 2*D < (min L H:ℕ))
    (hy : Localized D ν Y₁) (t : Twist) :
    Switch.Growth w.κ K (∑ x, currentPiece Y₁ t dx x) (∑ y, currentPiece Y₁ t dy y)
      (crossCost w D (196*D^2*ν) r M) := by
  let l := Radius.exponent w.κ r (volumeSum (r/2)) M
  have hl : 0 < l := Radius.exponent_pos w hr _ hm
  have ha := current_local hy hD (Or.inl rfl) t
  have hb := current_local hy hD (Or.inr rfl) t
  let J := 196*D^2*ν
  have hn : 0 ≤ J := (norm_nonneg _).trans (ha.norm 0)
  have hg : 0 ≤ coneCost D J r := (by positivity : 0 ≤ 2*J*J).trans (coneBase hr hD hn)
  intro s
  rw [orbit_cross]
  let C := coneCost D J r * exp (l*√D)^2 * exp (w.κ*√|s|)
  have hp : 0 ≤ C := by unfold C; positivity
  refine (cross_sum (show 0 < l/4 by positivity) hp _ ?_).trans_eq ?_
  swap
  · change C * rootVolume (l/4) 0 ^ 2 =
      coneCost D J r * exp (l*√D)^2 * rootVolume (l/4) 0 ^ 2 * exp (w.κ*√|s|)
    unfold C
    ring
  intro x y
  have ht := mul_nonneg (mul_nonneg hp (attenuation_pos (l/4) (rootDist 0 x)).le)
    (attenuation_pos (l/4) (rootDist 0 y)).le
  by_cases hx : currentPiece Y₁ t dx x = 0
  · simp only [hx,bracket,zero_mul,mul_zero,sub_zero,norm_zero]
    exact ht
  by_cases hz : currentPiece Y₁ t dy y = 0
  · simp only [hz,bracket,Flow.orbit,map_zero,zero_mul,mul_zero,sub_zero,norm_zero]
    exact ht
  have hx' := active_x (hy.disk x) hc (piece_ne hx)
  have hy' := active_y (hy.disk y) hc (piece_ne hz)
  refine (current_cone w h hm hk hD (ha.disk x) (hb.disk y) (ha.norm x) (hb.norm y) s).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (cross_decay hx' hy' (zero_le_one.trans hD) hl)
      (show 0 ≤ coneCost D J r * exp (l*√D) by positivity)) (exp_pos (w.κ*√|s|)).le).trans_eq ?_
  unfold C
  ring

end Flux
end FCI.Box
