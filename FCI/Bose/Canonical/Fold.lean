module

public import FCI.Bose.Canonical.Local

/-!
# An exact local decomposition of the double-removal weight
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

variable (t : Twist) (v : Full L H K)

theorem next_contact_cont : Continuous (fun x => contact t (removed t v x)) := by
  have hh : Continuous (fun p : ℂ × ℂ => ‖removed t (removed t v p.1) p.2‖^2) :=
    (continuous_pair ((probe_cont L H t).comp continuous_snd)
      ((removed_cont t v).comp continuous_fst)).norm.pow 2
  have h := continuous_parametric_integral_of_continuous (μ := volume)
    (f := fun x y => ‖removed t (removed t v x) y‖^2) hh (compact_dom L H)
  exact (continuous_const (y := weight)).mul h

theorem next_contact_int :
    IntegrableOn (fun x => contact t (removed t v x)) (dom L H) :=
  (next_contact_cont t v).continuousOn.integrableOn_compact (compact_dom ..)

variable [NeZero L] [NeZero H]

theorem near_joint : Integrable (Function.uncurry (fun x u => nearWeight u * dblDen t v x u))
    ((volume.restrict (dom L H)).prod volume) := by
  obtain ⟨M,hM,h⟩ := row_bound t L H K
  have hc : Continuous nearWeight := continuous_const.mul (bell_cont _)
  refine (((mass_int t v).mul_prod near_int).mul_const (M^4/2)).mono'
    (((hc.comp continuous_snd).mul (dblDen_cont t v)).aestronglyMeasurable)
      (Eventually.of_forall (fun p => ?_))
  obtain ⟨x,u⟩ := p
  have he : 0 ≤ dblDen t v x u := sq_nonneg _
  rw [Function.uncurry_apply_pair,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (near_pos _).le he),
    dblDen_eq,quadDen]
  have hh := (h (x+large u) _).trans (mul_le_mul_of_nonneg_left
    (h (x+large u) (removed t v x)) hM)
  refine (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hh 2) (by norm_num))
    (near_pos u).le).trans_eq ?_
  simp only [mass]
  ring

theorem near_local :
    near t v = weight * ∫ x in dom L H, localContact t (removed t v x) x := by
  have h := integral_integral_swap (f := fun x u => nearWeight u * dblDen t v x u) (near_joint t v)
  simp only [integral_const_mul] at h
  rw [near,show (fun u => nearWeight u * dblMean t v u) =
    (fun u => weight * (nearWeight u * ∫ x in dom L H, dblDen t v x u)) by
      funext u; rw [dblMean,mul_left_comm]]
  rw [integral_const_mul,← h]
  rfl

theorem near_le (h : ∀ z, 99/100 * wrapped L H (1/8192) z ≤ 1) : near t v ≤ twiceHit t v := by
  rw [near_local,twiceHit]
  exact mul_le_mul_of_nonneg_left (integral_mono_of_nonneg
    (Eventually.of_forall fun _ => localContact_nn ..) (next_contact_int ..)
    (Eventually.of_forall fun _ => local_upper _ _ h _)) weight_pos.le

theorem square :
    ∃ m₀ : ℕ, ∀ L H : ℕ, ∀ [NeZero L] [NeZero H], m₀ ≤ L → m₀ ≤ H →
      ∀ K n : ℕ, n+1 < K → ∀ t : Twist, ∀ v : Full L H K, Below n v →
        1/25 * contact t v + 1/4 * twiceHit t v ≤ ‖fullOp t v‖^2 := by
  obtain ⟨r,hr⟩ := square_reserve
  obtain ⟨s,hs⟩ := wrapped_le
  refine ⟨r+s, fun L H _ _ hl hh K n hn t v hv => ?_⟩
  have hu := near_le t v (hs L H (by omega) (by omega))
  exact le_trans (by linarith only [hu]) (hr L H (by omega) (by omega) K n hn t v hv)

end FCI.Bose.Canonical
