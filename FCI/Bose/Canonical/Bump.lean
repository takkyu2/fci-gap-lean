module

public import FCI.Bose.Canonical.Gradient

/-!
# A compact radial mean on one cell of the physical lattice
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Twist} {x y z u : ℂ}
variable {v : Full L H K}
open JetSeries Radial
variable {w : Full L H K} {p : ℂ → ℝ} {s a b : ℝ} {N : ℕ}

open Metric

def inset : ℝ := min 1 (min (width 1 / 2) (height 1 / 2))
def corner : ℂ := ⟨-inset,-inset⟩
def patch := Frame.tile 1 1 corner

theorem inset_pos : 0 < inset :=
  lt_min zero_lt_one (lt_min (half_pos (width_pos 1)) (half_pos (height_pos 1)))

theorem patch_includes (hz : ‖z‖ ≤ inset) : z ∈ patch := by
  have hu : inset ≤ width 1 / 2 := (min_le_right ..).trans (min_le_left ..)
  have hv : inset ≤ height 1 / 2 := (min_le_right ..).trans (min_le_right ..)
  have hr := abs_le.mp ((Complex.abs_re_le_norm z).trans hz)
  have hi := abs_le.mp ((Complex.abs_im_le_norm z).trans hz)
  rw [patch,mem_tile]
  exact ⟨⟨hr.1,by change _ ≤ -inset+_; linarith⟩,⟨hi.1,by change _ ≤ -inset+_; linarith⟩⟩

theorem patch_size (hz : z ∈ patch) : ‖z‖ ≤ 2 * Frame.span 1 1 := by
  have hh := tile_dist hz
  have he := tile_dist (show 0 ∈ Frame.tile 1 1 corner from
    patch_includes (by rw [norm_zero]; exact inset_pos.le))
  rw [dist_zero_left] at he
  rw [dist_eq_norm] at hh
  linarith [norm_le_norm_sub_add z corner]

def tent (z : ℂ) := max 0 (inset - ‖z‖)
theorem tent_nn (z : ℂ) : 0 ≤ tent z := le_max_left ..
theorem tent_cont : Continuous tent := by unfold tent; fun_prop

theorem tent_off (hz : z ∉ patch) : tent z = 0 :=
  max_eq_left (sub_nonpos.mpr (not_le.mp (mt patch_includes hz)).le)

theorem tent_int {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ → E}
    (hf : Continuous f) : Integrable (fun z => tent z • f z) := by
  apply (tent_cont.smul hf).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (compact_tile 1 1 corner)
  intro z hz
  by_contra hn
  apply hz
  change tent z • f z = 0
  rw [tent_off hn,zero_smul]

def stake := ∫ z, tent z

theorem stake_pos : 0 < stake := by
  have hi : Integrable tent := by
    simpa using tent_int (continuous_const (y := (1:ℝ)))
  exact integral_pos_of_integrable_nonneg_ne_zero tent_cont hi tent_nn
    (show tent 0 ≠ 0 by simp [tent,inset_pos])

theorem tent_mean {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    (∫ z in patch, tent z • f z) = stake • f 0 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by rw [tent_off hz,zero_smul]),
    stake,← integral_smul_const]
  refine plane_congr (tent_cont.smul hf.continuous) (tent_int hf.continuous)
    (tent_cont.smul continuous_const) (tent_int continuous_const) ?_
  intro r _
  have he (g : ℂ → ℂ) : circleAverage (fun z => tent z • g z) 0 r =
      max 0 (inset-|r|) • circleAverage g 0 r := by
    rw [← circleAverage_fun_smul]
    apply circleAverage_congr_sphere
    intro z hz
    dsimp only [tent]
    rw [mem_sphere_zero_iff_norm.mp hz]
  rw [he,he,hf.diffContOnCl.circleAverage,circleAverage_const]

end FCI.Bose.Canonical
