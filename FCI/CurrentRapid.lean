module

public import FCI.CurrentAverage

/-!
# The finite-rate estimate relative to the exact equal-mixture curvature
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

open Switch
omit [NeZero L] [NeZero H]
variable (w : Filtering.Window (δ/2)) (g : Gap V K c ε δ)

theorem trace_fast (hh : star K = K) (he : Switch.small w ≤ η)
    (ht : finrank ℂ V = 3) (h : Switch.Growth w.κ K A B C) :
    ‖tr3 (Switch.response K A B V.starProjection η)-1/3‖ ≤
        rapid w.κ (Switch.small w) C * η^2 := by
  have hs := rapid_bound hh (small_pos w) he h V
  apply le_trans _ hs
  have hp := tr3_norm ht (Switch.response K A B V.starProjection η - (1/3:ℂ) • V.starProjection)
  rw [mul_sub,mul_smul_comm,projection_sq,map_sub,map_smul,smul_eq_mul,trace_three ht,mul_one] at hp
  have hq : V.starProjection * Switch.response K A B V.starProjection η =
      Switch.response K A B V.starProjection η := by
    rw [hall_factor,mul_smul_comm,mul_smul_comm,← mul_assoc,← mul_assoc,projection_sq]
  rwa [hq] at hp

include g

theorem trace_all (he : 0 < η) (ht : finrank ℂ V = 3) (h : Switch.Growth w.κ K A B C)
    (hv : Variation K V.starProjection A X) (hu : Variation K V.starProjection B Y)
    (hd : ‖unitHall * tr3 (V.starProjection*bracket X Y)-1/3‖ ≤ 1) :
    ‖tr3 (Switch.response K A B V.starProjection η) -
      unitHall * tr3 (V.starProjection*bracket X Y)‖ ≤
      (Switch.factor w C + ((Switch.small w)^2)⁻¹)*η^2 := by
  have hs := small_pos w
  have hn := h.nonneg
  have hx := rapid_nn hs hn w.κ
  rw [Switch.factor,add_mul,add_mul]
  rcases le_total η (Switch.small w) with hη|hη
  · exact (trace_slow w g he hη ht h hv hu).trans (by
      apply le_add_of_le_of_nonneg _ (by positivity)
      exact le_add_of_nonneg_right (by positivity))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (1/3) _).trans (add_le_add ?_ ?_)
  · exact (trace_fast w g.self hη ht h).trans (le_add_of_nonneg_left (by positivity))
  rw [norm_sub_rev]
  refine hd.trans ?_
  rw [← div_eq_inv_mul,one_le_div (by positivity)]
  exact pow_le_pow_left₀ hs.le hη 2

end Flux
end FCI.Box
