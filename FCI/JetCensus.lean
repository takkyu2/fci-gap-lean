module

public import FCI.JetUniform

/-!
# Approximate Jensen bound after observing all spectators
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Metric Finset
namespace FCI.Repair

variable {I : Type} {U : Finset I} {P : I → ℂ} {c : ℂ} {R B : ℝ}

def total {Ω : Type*} [Fintype Ω] (f : Ω → ℂ → ℂ) (z : ℂ) := ∑ i, ‖f i z‖^2

def expense {Ω : Type*} [Fintype Ω] (f : Ω → ℂ → ℂ) (k : Ω → ℕ) (z : ℂ) :=
  ∑ i, ∑ j ∈ range (k i), ‖iteratedDeriv j (f i) z‖^2

def credit {Ω : Type*} [Fintype Ω] (f : Ω → ℂ → ℂ) (k : Ω → ℕ) (z : ℂ) :=
  ∑ i, (k i:ℝ) * ‖f i z‖^2

theorem census (hr : 0 < R) (hb : 1 ≤ B)
    (hp : Function.Injective P) (hs : ∀ z ∈ U, P z ∈ closedBall c |R|) (d : ℕ) :
    ∃ K ≥ (0:ℝ), ∀ {Ω : Type} [Fintype Ω] (f : Ω → ℂ → ℂ)
      (m : I → Ω → ℕ) (w : I → ℝ),
      (∀ i, Differentiable ℂ (f i)) → (∀ z ∈ U, ∀ i, m z i ≤ d) →
      (∀ z ∈ U, w z ≤ logWeight c R (P z)) →
      ∑ z ∈ U, w z * credit f (m z) c ≤
        B * total f c + 4 * exp (-(2*B)) * circleAverage (total f) c R +
          K * ∑ z ∈ U, expense f (m z) (P z) := by
  obtain ⟨K,hK,h⟩ := uniform hr hb hp hs d
  refine ⟨K,hK,fun {Ω} _ f m w hf hm hw => ?_⟩
  have hu (i : Ω) : (∑ z ∈ U, w z * ((m z i:ℝ) * ‖f i c‖^2)) ≤
      B * ‖f i c‖^2 + 4 * exp (-(2*B)) * edge c R (f i) +
        K * ∑ z ∈ U, ∑ j ∈ range (m z i), ‖iteratedDeriv j (f i) (P z)‖^2 := by
    have ht := h (fun z => m z i) (fun z hz => hm z hz i) _ (hf i)
    have he : (∑ z ∈ U, w z * ((m z i:ℝ) * ‖f i c‖^2)) ≤
        (∑ z ∈ U, (m z i:ℝ) * logWeight c R (P z)) * ‖f i c‖^2 := by
      rw [sum_mul]
      refine sum_le_sum fun z hz => ?_
      rw [← mul_assoc,mul_comm (w z)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hw z hz)
        (Nat.cast_nonneg _)) (sq_nonneg _)
    linarith only [ht,he]
  have hi : ∀ i ∈ univ, CircleIntegrable (fun z => ‖f i z‖^2) c R :=
    fun i _ => ((hf i).continuous.norm.pow 2).continuousOn.circleIntegrable hr.le
  have ht := sum_le_sum (s := univ) fun i _ => hu i
  rw [sum_comm,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,
    sum_comm (s := univ) (t := U)] at ht
  unfold credit total expense
  rw [circleAverage_fun_sum hi]
  simpa only [edge,mul_sum] using ht

end FCI.Repair
