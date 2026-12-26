module

public import FCI.FluxReach
public import FCI.FluxTrace

/-!
# Variation of a normalized trace against a distant Hamiltonian change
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

variable {c : ℝ}

omit [NeZero L] [NeZero H] in
theorem trace_variation (hg : Gap V K c η δ) (ht : finrank ℂ V = 3)
    (hv : Variation K V.starProjection A D) (B : EndC L H) (n : ℕ) :
    ‖tr3 (D*B)‖ ≤ 2*(4/δ*(‖A‖/4^n))*‖B‖ + ‖bracket B (driver K δ A n)‖ := by
  let X := driver K δ A n
  let Y := bracket X V.starProjection
  have hw := hv.subtract (projection_sq V) (proj_star V) hg.self hg.comm
    (driver_skew hg.self hv.self δ n)
  have he : tr3 (D*B) = tr3 ((D-Y)*B) + tr3 (V.starProjection*bracket B X) := by
    rw [← trace_move,← map_add,← add_mul,sub_add_cancel]
  rw [he]
  refine (norm_add_le ..).trans (add_le_add ?_ (tr3_norm ht _))
  exact (tangent_norm ht hw.tangent B).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hg.driver_error hv n) (by norm_num)) (norm_nonneg B))

theorem distant_trace (hg : Gap V K c η δ) (ht : finrank ℂ V = 3)
    (hv : Variation K V.starProjection A D) (hb : Disk x (R/16) B)
    (ha : Distant x R A) (h : Reach K δ R ε n) (he : (1:ℝ)/4^n ≤ ε) :
    ‖tr3 (D*B)‖ ≤ (2*(4/δ+n*duration δ)*‖A‖*‖B‖)*ε := by
  have hd := hg.positive
  refine (trace_variation hg ht hv B n).trans ((add_le_add le_rfl (h.far hb ha)).trans ?_)
  have hi := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*(4/δ)*‖A‖*‖B‖)
  rw [div_eq_mul_inv (1:ℝ)] at hi
  simp only [one_mul] at hi
  rw [div_eq_mul_inv ‖A‖]
  linarith only [hi]

end Flux
end FCI.Box
