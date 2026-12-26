module

public import FCI.LocalFold

/-!
# No overlap with cells reserved for subsequent detections
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Finset
namespace FCI.Box
open Radial _root_.FCI.Frame

variable {L H : ℕ} [NeZero L] [NeZero H] (t : Deformation) (v : Space L H)

theorem localPair_far (t : Twist) (v : Space L H) (hl : 130 ≤ L) (hh : 130 ≤ H) {B : ℝ} (hb : CellBound B)
    (u : Cell L H) {z : ℂ} (hz : z ∈ tile 1 1 0) :
    localPair (original t) v (z+Z (loc u)) + farPair t u (64+2*B) v ≤ contact t v := by
  let x := z+Z (loc u)
  have hc := maskDensity_cont (original t) v hl hh x
  rw [localPair_eq (original t) v hl hh,cell_integral hc (maskDensity_move (original t) v x),farPair,
    ← pairCell_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  by_cases hy : sep u y ≤ 64+2*B
  · rw [ite_eq_left hy,add_zero,pairCell_global]
    refine mul_le_mul_of_nonneg_left ?_ (by unfold pairWeight; positivity)
    have ht := (compact_tile 1 1 0)
    have ha : Continuous (fun w => w+Z (loc y)) := continuous_id.add_const _
    apply integral_mono ((hc.comp ha).continuousOn.integrableOn_compact ht)
      (((density_continuous t v).comp ha).continuousOn.integrableOn_compact ht)
    intro w
    exact mul_le_of_le_one_left (density_nonneg t v _) (wrapped_le hl hh _)
  · rw [ite_eq_right hy]
    have he : ∫ w in tile 1 1 0, maskDensity (original t) v x (w+Z (loc y)) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_mem (compact_tile 1 1 0).measurableSet] with w hw
      rw [maskDensity,wrapped_far hb hy hz hw,zero_mul]
      rfl
    rw [he,mul_zero,zero_add]

omit [NeZero L] [NeZero H] in
theorem afterDensity_cont :
    Continuous (fun p : ℂ × ℂ => mDensity t (bn t v p.1) p.2) := by
  simp only [← bn_density]
  exact (((Complex.continuous_ofReal.comp (env_cont.comp continuous_snd)).pow 2).smul
    (bx_dyn t continuous_snd ((bn_cont t v).comp continuous_fst))).norm.pow 2

def nearAt (x : ℂ) := localPair t (bn t v x) x

theorem nearAt_cont (hl : 130 ≤ L) (hh : 130 ≤ H) : Continuous (nearAt t v) := by
  change Continuous (fun x => localPair t (bn t v x) x)
  have he (w : Space L H) := localPair_eq t w hl hh
  simp only [he]
  refine continuous_const.mul ?_
  apply continuous_parametric_integral_of_continuous (f := fun x y => maskDensity t (bn t v x) x y)
    _ (compact_tile L H 0)
  exact ((wrapped_cont hl hh).comp (continuous_snd.sub continuous_fst)).mul (afterDensity_cont t v)

omit [NeZero L] [NeZero H] in
theorem nearAt_move (x : ℂ) (i : Site) : nearAt t v (x+periods L H i) = nearAt t v x := by
  rw [nearAt,nearAt,bn_move,localPair,localPair]
  congr 1
  apply integral_congr_ae
  filter_upwards with s
  rw [mDensity_scale,norm_pow,wind_norm,one_pow,one_pow,one_mul,
    add_right_comm x (periods L H i),periods_pos,mDensity_periodic]

end FCI.Box
