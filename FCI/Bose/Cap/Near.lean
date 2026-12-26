module

public import FCI.Bose.Cap.Region
public import FCI.Bose.Cap.Tail

/-!
# The periodized short-range cost is paid for by nearby tiles up to one percent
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
theorem selected_cont (f : SiteId L H → Bool) (t : Twist) (v : Full L H K) :
    Continuous (fun x => selected f t (removed t v x)) := by
  let G := grid L H K t
  simp_rw [←G.keep_ip,ip]
  exact Complex.continuous_re.comp ((removed_cont t v).inner (𝕜:=ℂ)
    ((G.keep f).continuous_of_finiteDimensional.comp (removed_cont t v)))

theorem Fit.cut_integral (h : Fit P L H t) (hv : Limited c v) (hc : 1 ≤ c)
    (hw : ∀ z, 99/100 * Canonical.wrapped L H (1/8192) z ≤ 1)
    (hr : tail P c R ≤ 1/100) (i : SiteId L H) :
    weight * (∫ z in Canonical.patch, localContact t (removed t v (atTile i z)) (atTile i z)) ≤
    weight * (∫ z in Canonical.patch, selected (fun j => farAt R j.1 i.1) t
      (removed t v (atTile i z))) + 1/100 * portion t v i := by
  have hf := ((selected_cont (fun j => farAt R j.1 i.1) t v).comp
    (cont_atTile i)).continuousOn.integrableOn_compact patch_compact (μ:=volume)
  have hm := ((mass_cont t v).comp (cont_atTile i)).continuousOn.integrableOn_compact patch_compact (μ:=volume)
  unfold Function.comp at hf hm
  rw [portion,mul_left_comm ((1:ℝ)/100),←mul_add,← integral_const_mul ((1:ℝ)/100),
    ←integral_add hf (hm.const_mul (1/100))]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on
    (((local_cont t v).comp (cont_atTile i)).continuousOn.integrableOn_compact patch_compact)
    (hf.add (hm.const_mul (1/100))) patch_compact.measurableSet ?_) weight_pos.le
  intro z hz
  exact (h.local_cut (hv.removed t _) hc hw i hz R).trans
    (add_le_add_right (mul_le_mul_of_nonneg_right hr (sq_nonneg _)) _)

theorem Fit.near (h : Fit P L H t) (hv : Limited c v) (hc : 1 ≤ c)
    (hw : ∀ z, 99/100 * Canonical.wrapped L H (1/8192) z ≤ 1)
    (hr : tail P c R ≤ 1/100) :
    Canonical.near t v ≤ shortPairs (farAt R) t v + 1/100*contact t v := by
  rw [near_mosaic,shortPairs,← portion_total,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => h.cut_integral hv hc hw hr i

end FCI.Bose.Cap
