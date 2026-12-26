module

public import FCI.Bose.Cap.Mosaic

/-!
# Bounding the conditional contact after the first loss
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Cap
open Box MeasureTheory Canonical Hol
variable {L H K n m : ℕ} {t s : Twist} {v w : Full L H K}
open _root_.FCI.Frame JetSeries Radial
variable {i j : SiteId L H} {x y : ℂ} {r R : ℝ}
variable [NeZero L] [NeZero H] {P : Envelope} {c : ℕ}

omit [NeZero L] [NeZero H] in
theorem Limited.removed (hv : Limited c v) (t : Twist) (x : ℂ) :
    Limited c (Canonical.removed t v x) := by
  rw [Canonical.removed,hitAt]
  simpa only [detect_two] using hv.detected (twoWord (Canonical.probe L H t x))

theorem Fit.portion_le (h : Fit P L H t) (hv : Limited c v) (hc : 1 ≤ c) (i : SiteId L H) :
    portion t v i ≤ (P.M^2*c)^2*‖v‖^2 := by
  let p := (grid L H K t).rule i
  rw [← p.portion_eq]
  calc
    _ ≤ ∑ u, p.price u * ((P.M^2*c)^2*‖v‖^2) := by
      refine sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (p.price_nn u)
      rw [←mul_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
      have he := detect_norm hc hv (twoWord (Canonical.probe L H t (p.point u)))
      rw [detect_two] at he
      rw [mul_assoc]
      exact he.trans (mul_le_mul_of_nonneg_right (h.pair_size i (p.inside u)) (by positivity))
    _ = _ := by rw [←sum_mul,p.unit,one_mul]

theorem weighted_portion {C : ℝ} (t : Twist) (v : Full L H K) (x : ℂ) (j : SiteId L H)
    (h : ∀ z ∈ Canonical.patch, windowAt L H x (atTile j z) ≤ C) :
    portionAt t v x j ≤ C*portion t v j := by
  rw [portionAt,portion,mul_left_comm C,← integral_const_mul C]
  have hm := ((mass_cont t v).comp (cont_atTile j)).continuousOn.integrableOn_compact patch_compact (μ:=volume)
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on ?_ (hm.const_mul C)
    patch_compact.measurableSet (fun z hz => mul_le_mul_of_nonneg_right (h z hz) (sq_nonneg _))) weight_pos.le
  exact (((window_row L H x).comp (cont_atTile j)).mul
    ((mass_cont t v).comp (cont_atTile j))).continuousOn.integrableOn_compact patch_compact

end FCI.Bose.Cap
