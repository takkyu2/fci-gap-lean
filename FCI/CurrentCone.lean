module

public import FCI.CurrentCross
public import FCI.TimeTrade

/-!
# Uniform two-current commutator inside and outside the propagation cone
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

def coneCost (D ν r : ℝ) := 2*ν*(exp (4*r*D)*ν)*(volumeSum (r/2)+1)

theorem coneBase (hr : 0 < r) (hD : 1 ≤ D) (hn : 0 ≤ ν) :
    2*ν*ν ≤ coneCost D ν r := by
  have hd : 0 ≤ D := zero_le_one.trans hD
  have hv := volumeSum_pos (r/2)
  have ht : 1 ≤ exp (4*r*D) := one_le_exp_iff.mpr (by positivity)
  unfold coneCost
  apply le_trans _ (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left hv))
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hn ht) (by positivity)

theorem current_cone (h : Distributed (Scale.linear L H hr) M K) (hm : 0 ≤ M)
    (hk : star K = K) (hD : 1 ≤ D) (ha : Disk x D A) (hb : Disk y D B)
    (hu : ‖A‖ ≤ ν) (hv : ‖B‖ ≤ ν) (s : ℝ) :
    let l := Radius.exponent w.κ r (volumeSum (r/2)) M
    ‖bracket A (Flow.orbit K B s)‖ ≤
      coneCost D ν r * exp (l*√D) * attenuation l (√(sep x y/2)) * exp (w.κ*√|s|) := by
  let l := Radius.exponent w.κ r (volumeSum (r/2)) M
  have hl : 0 < l := Radius.exponent_pos w hr _ hm
  have hn := (norm_nonneg _).trans hu
  have hd := zero_le_one.trans hD
  have hs := volumeSum_pos (r/2)
  have ht := w.pos
  dsimp only
  change _ ≤ coneCost D ν r * exp (l*√D) * attenuation l (√(sep x y/2)) * exp (w.κ*√|s|)
  have hc := coneBase hr hD hn
  rcases le_or_gt (sep x y/2) D with hR|hR
  · refine (bracket_norm ..).trans ((mul_le_mul
      (mul_le_mul_of_nonneg_left hu (by norm_num)) ((orbit_norm hk B s).trans hv)
      (norm_nonneg _) (by positivity)).trans (hc.trans ?_))
    have hf : 0 ≤ coneCost D ν r := (by positivity : 0 ≤ 2*ν*ν).trans hc
    rw [attenuation,mul_assoc (coneCost ..),← exp_add]
    apply le_trans _ (le_mul_of_one_le_right (by positivity) (one_le_exp_iff.mpr (by positivity)))
    apply le_mul_of_one_le_right hf (one_le_exp_iff.mpr ?_)
    linarith only [mul_le_mul_of_nonneg_left (sqrt_le_sqrt hR) hl.le]
  have hf := ha.far (x := y) (R := sep x y/2) (by rw [sep_symm y x]; linarith)
  have ho := Series.atom (d := Scale.linear L H hr) (x := y) (R := D) hd hb
  have he := h.trade w hm hk ho (hD.trans hR.le) s
  refine (hf.bracket_bound _).trans ((mul_le_mul_of_nonneg_left he (by positivity)).trans ?_)
  calc
    _ ≤ coneCost D ν r * attenuation l (√(sep x y/2)) * exp (w.κ*√|s|) := by
      unfold coneCost attenuation
      rw [mul_comm ‖B‖]
      simp only [← mul_assoc]
      gcongr
    _ ≤ _ := by
      have hi : 0 ≤ coneCost D ν r := (by positivity : 0 ≤ 2*ν*ν).trans hc
      unfold attenuation
      gcongr
      exact le_mul_of_one_le_right hi (one_le_exp_iff.mpr (by positivity))

end Flux
end FCI.Box
