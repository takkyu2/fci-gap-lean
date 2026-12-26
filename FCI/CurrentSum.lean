module

public import FCI.CurrentCross
public import FCI.RootVolume

/-!
# Summing the crossed spatial weight on an arbitrary torus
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

theorem cross_decay (hx : Edge D x.1) (hy : Edge D y.2) (hD : 0 ≤ D) (hl : 0 < ℓ) :
    attenuation ℓ (√(sep x y/2)) ≤ exp (ℓ*√D) * attenuation (ℓ/4) (rootDist 0 x) *
      attenuation (ℓ/4) (rootDist 0 y) := by
  simp only [attenuation,← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (cross_root hx hy hD) hl.le]

theorem cross_sum (hl : 0 < ℓ) (hc : 0 ≤ C) (I : Cell L H → Cell L H → EndC L H)
    (hh : ∀ x y, ‖I x y‖ ≤ C * attenuation ℓ (rootDist 0 x) * attenuation ℓ (rootDist 0 y)) :
    ‖∑ x, ∑ y, I x y‖ ≤ C * rootVolume ℓ 0 ^ 2 := by
  let f := fun x : Cell L H => attenuation ℓ (rootDist 0 x)
  have hs : ∑ x, f x ≤ rootVolume ℓ 0 := by
    simpa only [pow_zero,one_mul,f] using rootVolume_sum hl 0 (0:Cell L H)
  refine (norm_sum_le ..).trans ((sum_le_sum (fun x _ => (norm_sum_le ..).trans
    (sum_le_sum fun y _ => hh x y))).trans ?_)
  change ∑ x, ∑ y, C*f x*f y ≤ _
  simp only [← Finset.mul_sum,← Finset.sum_mul]
  rw [sq,← mul_assoc]
  have hf : 0 ≤ ∑ x, f x := sum_nonneg fun _ _ => (attenuation_pos ..).le
  have := rootVolume_nn ℓ 0
  gcongr

omit [NeZero L] [NeZero H] in
theorem orbit_cross (K : EndC L H) (Y₁ Y₂ : Terms L H) (s : ℝ) :
    bracket (∑ x, Y₁ x) (Flow.orbit K (∑ y, Y₂ y) s) =
      ∑ x, ∑ y, bracket (Y₁ x) (Flow.orbit K (Y₂ y) s) := by
  simp only [Flow.orbit,map_sum,bracket,sum_mul,mul_sum,sum_sub_distrib]
  rw [sum_comm]

end Flux
end FCI.Box
