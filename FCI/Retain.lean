module

public import FCI.DoubleCells

/-!
# Exact transfer from complex coordinates to the ordered second hit
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Finset
namespace FCI.Box
open Fock _root_.FCI.Frame

variable {L H : ℕ} [NeZero L] [NeZero H] (t : Twist) (v : Space L H)

theorem bx_hit (u : Cell L H) (z : ℂ) :
    bx L H (original t) (z+Z (loc u)) v = bridge t (0 : Cell L H) (loc u) z ^ 2 • hit t u none z v := by
  have he := probe_shift t (0 : Cell L H) (loc u) z .two v
  rw [land,cellOf_loc,zero_add,show Scan.two.p = 2 by rfl] at he
  rw [hit_pair,← he,probe,
    show localRow t (0 : Cell L H) = row t from funext (local_origin t)]
  rfl

theorem farPair_scale (u : Cell L H) (R : ℝ) (a : ℂ) :
    farPair t u R (a • v) = ‖a‖^2 * farPair t u R v := by
  rw [farPair,farPair,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  split
  · rw [mul_zero]
  · exact energy_smul ..

theorem farPair_hit (u : Cell L H) (R : ℝ) (z : ℂ) :
    intensity none z * farPair t u R (hit t u none z v) =
      pairWeight * farPair t u R (bn (original t) v (z+Z (loc u))) := by
  rw [bn,bx_hit,farPair_scale,farPair_scale,norm_pow,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (env_pos _),← pow_mul,← pow_mul,show 2*2=4 by rfl,
    env_four,bridge_norm,← exp_nat_mul,← mul_assoc (exp _),← exp_add,intensity,mul_assoc]
  push_cast
  rw [show -2*‖z+Z (loc u)‖^2 + 4*((‖z+Z (loc u)‖^2-‖z‖^2)/2) = -2*‖z‖^2 by ring]

theorem retained_local (hl : 130 ≤ L) (hh : 130 ≤ H) {B : ℝ} (hb : CellBound B) :
    nearDouble (original t) v + pairRetained t (64+2*B) v ≤ doublePair (original t) v := by
  rw [near_cells (original t) v hl hh,double_cells,pairRetained,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun u _ => ?_
  have ht := compact_tile 1 1 0
  have hu : Continuous (fun z => z+Z (loc u)) := continuous_id.add_const _
  have hk : 0 ≤ pairWeight := by unfold pairWeight; positivity
  have hi := ((nearAt_cont (original t) v hl hh).comp hu).continuousOn.integrableOn_compact (μ := volume) ht
  have hj := ((afterPair_cont (original t) v).comp hu).continuousOn.integrableOn_compact (μ := volume) ht
  have hg := again_integral t u (64+2*B) v
  simp only [Function.comp_def] at hi hj
  rw [pairAgain,← integral_const_mul,← integral_const_mul,← integral_add (hi.const_mul _) hg]
  apply integral_mono_ae ((hi.const_mul _).add hg) (hj.const_mul _)
  filter_upwards [ae_restrict_mem ht.measurableSet] with z hz
  simp only [Pi.add_apply,nearAt,afterPair,farPair_hit,← mul_add]
  exact mul_le_mul_of_nonneg_left (localPair_far t _ hl hh hb u hz) hk

end FCI.Box
