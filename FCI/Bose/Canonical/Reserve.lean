module

public import FCI.Bose.Canonical.CrossMatrix

/-!
# Uniform contact reserve with an explicitly local subtraction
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
open Cert (Good Row Block acc acc_congr acc_left acc_right unitScale)
open EvenCert (triples rotation vector scaledTerm scaledC rows triples_mem)
open Cert (K₄ mix fourScale)

theorem rows_combined [NeZero L] [NeZero H] (hl : m ≤ L) (hh : m ≤ H)
    {ε : ℝ} (he : 0 ≤ ε) (hm : JetSlack (m/2) ε) (hv : Below n v) (hn : n < K) :
    -crossCost t v ≤ acc rows Cert.ellPrice * contact t v + threeSpend t v ε := by
  have h := Cert.acc_le (l := rows) fun r hr =>
    row_integral t v ε hl hh he hm hv hn (EvenCert.good hr)
  rw [Cert.acc_add,← acc_right] at h
  simpa only [crossCost,threeSpend,acc,mul_neg,sum_neg_distrib] using h

theorem transfer :
    ∃ m₀ : ℕ, ∀ L H : ℕ, ∀ [NeZero L] [NeZero H], m₀ ≤ L → m₀ ≤ H →
      ∀ K n : ℕ, n < K → ∀ t : Twist, ∀ v : Full L H K, Below n v →
        0 ≤ acc rows Cert.ellPrice * contact t v + singleCost t v +
          EvenCert.tripleCost * third t v + EvenCert.quadCost * fourth t v + 9/10 * near t v := by
  obtain ⟨ε,he,hf⟩ := EvenCert.slack
  obtain ⟨m₀,h₀⟩ := eventually_atTop.mp (jet_slack he)
  refine ⟨2*m₀,fun L H _ _ hl hh K n hn t v hv => ?_⟩
  have h := rows_combined t v hl hh he.le (h₀ _ (by omega)) hv hn
  rw [crossCost_eq] at h
  linarith only [h,threeSpend_bound t v ε hf,budget t v]

theorem square_reserve :
    ∃ m₀ : ℕ, ∀ L H : ℕ, ∀ [NeZero L] [NeZero H], m₀ ≤ L → m₀ ≤ H →
      ∀ K n : ℕ, n+1 < K → ∀ t : Twist, ∀ v : Full L H K, Below n v →
        1/25 * contact t v + twiceHit t v - 3/4 * near t v ≤ ‖fullOp t v‖^2 := by
  obtain ⟨m₁,h₁⟩ := transfer
  obtain ⟨m₂,h₂⟩ := pairCost_lower
  obtain ⟨m₃,h₃⟩ := short_sample
  refine ⟨m₁+m₂+m₃,fun L H _ _ hl hh K n hn t v hv => ?_⟩
  have hs : Sampled L H t := h₃ L H (by omega) (by omega) t
  have hn' : n < K := by omega
  exact (EvenCert.reserve (contact_nn ..) (near_nn ..) (h₂ L H (by omega) (by omega) K t v)
    (third_upper hs hn' hv) (fourth_upper hs hn' hv)
    (h₁ L H (by omega) (by omega) K n hn' t v hv)).trans (damped_square t hv hn)

end FCI.Bose.Canonical
