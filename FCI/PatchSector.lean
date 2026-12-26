module

public import FCI.PatchMeter

/-!
# Transferring a comparison on pure states of each charge to a cooled ensemble
-/

@[expose] public section
noncomputable section
open Real Finset
open scoped Fin.CommRing
namespace FCI.Box.Patch
open _root_.FCI.Frame Cooling Fock Screen Harmonic


variable {D J n : ℕ} [NeZero D] {t : Twist}
    {b : Pulse (Space D D)} {P : LocalRates} {m z a M R δ c C μ : ℝ}
    {A B Z : EndC D D} {v : Space D D} {I : Type} [Fintype I]

def OnUnits (t : Twist) (J : ℕ) (A B : EndC D D) :=
  ∀ n ≤ J, ∀ v ∈ ground D D t n, ‖v‖ = 1 → |Cooling.val A v| ≤ Cooling.val B v

omit [NeZero D] in
theorem OnUnits.sector (h : OnUnits t J A B) (hn : n ≤ J) (hv : v ∈ ground D D t n) :
    |Cooling.val A v| ≤ Cooling.val B v := by
  by_cases he : v = 0
  · simp [he,Cooling.val]
  have hp := norm_pos_iff.mpr he
  let d : ℂ := (‖v‖⁻¹:ℝ)
  have hd : ‖d‖ = ‖v‖⁻¹ := by
    rw [show d = Complex.ofReal (‖v‖⁻¹) from rfl,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hp)]
  have hi := h n hn (d • v) (Submodule.smul_mem _ _ hv)
    (by rw [norm_smul,hd,inv_mul_cancel₀ hp.ne'])
  change |energy A.toLinearMap (d • v)| ≤ energy B.toLinearMap (d • v) at hi
  rw [energy_smul,energy_smul,abs_mul,abs_of_nonneg (sq_nonneg _)] at hi
  exact le_of_mul_le_mul_left hi (by rw [hd]; positivity)

theorem OnUnits.kernel (h : OnUnits t J A B) (hm : D*D = 3*J)
    (ha : Conserves A.toLinearMap) (hb : Conserves B.toLinearMap)
    (hv : aux t v = 0) :
    |Cooling.val A v| ≤ Cooling.val B v := by
  change |energy A.toLinearMap v| ≤ energy B.toLinearMap v
  rw [ha.energy_sum,hb.energy_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun k _ => ?_)
  by_cases he : slice k v = 0
  · simp [energy,he]
  have hk := ground_slice hv k
  exact h.sector (ground_index hm hk he) hk

theorem OnUnits.final (h : OnUnits t J A B) (hb : Cooled b t J μ c C)
    (ha : Conserves A.toLinearMap) (he : Conserves B.toLinearMap)
    (w : I → Space D D) :
    |finalValue w b A| ≤ finalValue w b B :=
  (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => hb.gap.abs_compare
    (fun _ hv => h.kernel hb.filling ha he (hb.relax.zero hv)) (w i))

omit [NeZero D] in
theorem final_total {U : Type} (s : Finset U) (X : U → EndC D D)
    (h : Pulse.Gapped b a c) (w : I → Space D D) :
    finalValue w b (∑ i ∈ s, X i) = ∑ i ∈ s, finalValue w b (X i) := by
  unfold finalValue
  rw [sum_comm (s := s)]
  exact sum_congr rfl fun i _ => map_sum (h.functional (w i)) X s

omit [NeZero D] in
theorem average_total {U : Type} (s : Finset U) (X : U → EndC D D) (w : I → Space D D) :
    averageValue w (∑ i ∈ s, X i) = ∑ i ∈ s, averageValue w (X i) := by
  unfold averageValue
  rw [sum_comm (s := s)]
  exact sum_congr rfl fun i _ => map_sum (expectation (w i)) X s

end FCI.Box.Patch
