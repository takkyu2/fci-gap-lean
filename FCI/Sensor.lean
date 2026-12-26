module

public import FCI.FiniteNet

/-!
# Fixed sensors control the boundary term and the exceptional triple jet

We use the unnormalised contacts at the selected offsets. Coefficients
may depend on this fixed finite set, never on box, twist or state.
-/

@[expose] public section
noncomputable section
open Real Finset Metric MeasureTheory
namespace FCI.Box
open _root_.FCI.Frame Fock

variable {L H : ℕ} {U : Finset ℂ}

def sense (U : Finset ℂ) (b : Scan) (t : Twist) (v : Space L H) :=
  ∑ z ∈ U, ∑ x, ‖probe b t v x z‖^2

def netFactor := 4*scanScale

theorem netFactor_pos : 0 < netFactor := mul_pos (by norm_num) scanScale_pos

variable (b : Scan) (t : Twist) (v : Space L H)

theorem sense_nn (U : Finset ℂ) : 0 ≤ sense U b t v :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem sense_one {z : ℂ} (hz : z ∈ U) :
    signal b t v z ≤ sense U b t v := by
  apply (signal_le_bank b t v z).trans
  rw [PiLp.norm_sq_eq_of_L2]
  exact single_le_sum (f := fun w => ∑ x, ‖probe b t v x w‖^2)
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) hz

variable [NeZero L] [NeZero H]

theorem Net.bound (h : Net U) (z : ℂ) :
    signal b t v z ≤ netFactor * sense U b t v := by
  obtain ⟨u,hu,hh⟩ := signal_max b t v
  obtain ⟨w,hw,huw⟩ := h.covers u hu
  exact (hh z).trans ((near_peak b t v hh hu huw).trans
    (mul_le_mul_of_nonneg_left (sense_one b t v hw) netFactor_pos.le))

theorem Net.samples_le (h : Net U) :
    samples (lower L H t) v ≤ netFactor * sense U .two t v := by
  have he := h.bound .two t v 0
  simp only [signal,reading_sample] at he
  exact he

theorem Net.derivatives (h : Net U) (z : ℂ) (j : ℕ) :
    (∑ x, ‖iteratedDeriv j (probe b t v x) z‖^2) ≤
      ((j.factorial:ℝ)^2 * ceilingScale (1+‖z‖) * netFactor) * sense U b t v := by
  rw [mul_assoc _ netFactor]
  exact bank_derivatives b t v (h.bound b t v) z j

theorem Net.boundary (h : Net U) {c : ℂ} {n : ℕ} (hn : 1000 ≤ n)
    (hc : 2000*‖c‖ ≤ Grid.radius n) :
    ∑ x, exp (-(2*Grid.ceiling b n)) * edgeState c (Grid.radius n) (probe b t v x) ≤
      netFactor * sense U b t v := by
  have hi : ∀ x ∈ univ, CircleIntegrable (fun z => ‖probe b t v x z‖^2) c (Grid.radius n) :=
    fun x _ => ((probe_diff t x b v).continuous.norm.pow 2).continuousOn.circleIntegrable
      (Grid.radius_pos (by omega)).le
  unfold edgeState
  rw [← mul_sum,← circleAverage_fun_sum hi,Real.exp_neg,← div_eq_inv_mul,
    div_le_iff₀ (exp_pos _),mul_comm]
  apply circleAverage_mono_on_of_le_circle (CircleIntegrable.fun_sum _ hi)
  intro z hz
  rw [probe_sum]
  exact mul_le_mul (exp_le_exp.mpr (Grid.boundary_budget b hc hz)) (h.bound b t v z)
    (signal_nn ..) (exp_pos _).le

end FCI.Box
