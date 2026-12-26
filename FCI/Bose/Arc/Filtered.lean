module

public import FCI.Bose.Arc.Chord
public import FCI.TimeTrade
public import FCI.RootVolume

/-!
# Localization of the exact spectral transport generator
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical.Arc
open Cooling Box Screen Fock Flow Flow.Resolution MeasureTheory Metric Radius
variable {L H : ℕ} {r V M N R D δ : ℝ} {x y c : Cell L H}
  {A B K : EndD L H} {S T : Finset (Cell L H)} {d : Scale L H r V} {t : ℝ}
open _root_.FCI.Frame
variable {Δ : ℝ} (w : Filtering.Window Δ)

theorem Distributed.trade (h : Distributed d M K) (hm : 0 ≤ M)
    (hk : star K = K) (ha : Series d x N A) (hR : 1 ≤ R) (t : ℝ) :
    error (Spin.Supported.space (towers (d.region x R)) 0) (orbit K A t) ≤
      N*(V+1)*exp (-exponent w.κ r V M*√R)*exp (w.κ*√|t|) := by
  have hv := d.size
  have hn := ha.nn
  rcases time_or_space (V := V) w d.rate hm hR t with he|he
  · refine (h.orbit_error hm hk ha t R).trans (le_trans ?_ (le_mul_of_one_le_right
      (by positivity) (one_le_exp_iff.mpr (mul_nonneg w.pos.le (sqrt_nonneg _)))))
    exact mul_le_mul (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hn)
      (exp_le_exp.mpr he) (exp_pos _).le (by positivity)
  refine (error_norm _ _).trans ((orbit_norm hk A t).trans (ha.norm.trans ?_))
  rw [mul_assoc (N*(V+1)),← exp_add]
  exact (le_mul_of_one_le_right hn (le_add_of_nonneg_left hv)).trans
    (le_mul_of_one_le_right (by positivity) (one_le_exp_iff.mpr (by linarith only [he])))

theorem transport_sum (hk : star K = K) {I : Type*} [Fintype I] (F : I → EndD L H) :
    Flow.transport w K (∑ i, F i) = ∑ i, Flow.transport w K (F i) := by
  have he (t) : primitive K (∑ i, F i) t = ∑ i, primitive K (F i) t := by
    simp only [primitive,Flow.orbit,map_sum]
    exact intervalIntegral.integral_finsetSum (f := fun i => orbit K (F i))
      (fun i _ => (orbit_cont ..).intervalIntegrable ..)
  simp only [Flow.transport,Flow.average,he]
  have hh (t) : w.w t • (∑ i, primitive K (F i) t) = ∑ i, w.w t • primitive K (F i) t :=
    Finset.smul_sum
  simp_rw [hh]
  rw [integral_finsetSum _ (fun i _ => primitive_int w hk (F i))]
  exact Finset.smul_sum


theorem Distributed.remote (h : Distributed d M K) (hm : 0 ≤ M)
    (hk : star K = K) (ha : Series d x N A) (hR : 1 ≤ R) :
    error (Spin.Supported.space (towers (d.region x R)) 0) (Flow.transport w K A) ≤
      N*(V+1)*exp (-exponent w.κ r V M*√R)*w.mass := by
  have hv := d.size
  have hn := ha.nn
  exact (filter_pair w hk (by positivity) (h.trade w hm hk ha hR)).2

theorem fixed_action {S T : Finset (Cell L H)} (ha : Spin.Supported (towers S) 0 A)
    (he : Disjoint S T) (B : EndD L H) :
    ‖adjointAction A B‖ ≤ 2*‖A‖*error (Spin.Supported.space (towers T) 0) B := by
  obtain ⟨Y,hy,h⟩ := nearest (Spin.Supported.space (towers T) 0) B
  have hh := (adjointAction A).le_opNorm (B-Y)
  rw [map_sub,(commutes_iff ..).mp (ha.commute (show Spin.Supported (towers T) 0 Y
    from hy) (towers_disjoint he)),sub_zero,← h] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (action_norm A)
    (show 0 ≤ error (Spin.Supported.space (towers T) 0) B from infDist_nonneg))

end FCI.Bose.Canonical.Arc
