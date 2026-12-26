module

public import FCI.RowIntegral

/-!
# Exchanging the low three-body sum for the signed four-body cost
-/

@[expose] public section
noncomputable section
open Finset Real Filter Topology
namespace FCI.Box
open Cert (Row Good acc acc_congr acc_left acc_right acc_le unitScale)

variable {L H m : ℕ} (t : Deformation) (v : Space L H)

def crossCost := acc Cert.rows fun r => unitScale r.t * rowCross t v r

theorem rows_combined [NeZero L] [NeZero H] (hl : m ≤ L) (hh : m ≤ H)
    {ε : ℝ} (he : 0 ≤ ε) (hm : JetSlack m ε) :
    crossCost t v ≤ 890020/1000000 * mContact t v + threeSpend t v ε := by
  refine (acc_le (l := Cert.rows) fun r hr => row_integral t v ε hl hh he hm (Cert.good hr)).trans ?_
  rw [Cert.acc_add,← acc_right]
  exact add_le_add (mul_le_mul_of_nonneg_right Cert.ellPrice_bound.le (mContact_nonneg ..)) le_rfl

theorem cross_exchange_bound :
    ∃ m₀ : ℕ, ∀ L H : ℕ, ∀ [NeZero L] [NeZero H], m₀ ≤ L → m₀ ≤ H →
      ∀ t : Deformation, ∀ v : Space L H,
        crossCost t v ≤ singleCost t v + 895/1000*mContact t v := by
  obtain ⟨ε,he,hf⟩ := Cert.slack
  obtain ⟨m₀,h₀⟩ := eventually_atTop.mp ((jet_slack he).and
    ((windingError_zero 0 0).eventually_lt_const (by norm_num : (0:ℝ) < 1/1000)))
  obtain ⟨ha,hb⟩ := h₀ m₀ le_rfl
  refine ⟨m₀,fun L H _ _ hl hh t v => ?_⟩
  have h := rows_combined t v hl hh he.le ha
  have ht := threeSpend_bound t v ε hf hl hh
  have hc := mContact_nonneg t v
  linarith only [hc,mul_le_mul_of_nonneg_right hb.le hc,h,ht]

theorem cross_square :
    ∃ m₀ : ℕ, ∀ L H : ℕ, ∀ [NeZero L] [NeZero H], m₀ ≤ L → m₀ ≤ H →
      ∀ t : Deformation, ∀ v : Space L H, doublePair t v + 7/1000*mContact t v +
        912/1000*crossCost t v ≤ ‖mOperator L H t v‖^2 := by
  obtain ⟨m₁,h₁⟩ := cross_exchange_bound
  obtain ⟨m₂,h₂⟩ := pairCost_lower (by norm_num : (0:ℝ) < 1/10000)
  refine ⟨max m₁ m₂,fun L H _ _ hl hh t v => ?_⟩
  have h := h₁ L H ((le_max_left ..).trans hl) ((le_max_left ..).trans hh) t v
  have g := h₂ L H ((le_max_right ..).trans hl) ((le_max_right ..).trans hh) t v
  linarith only [damped_square t v,h,g,mContact_nonneg t v]

end FCI.Box
