module

public import FCI.JetPenalty

/-!
# Uniformity over configurations and boxes

We fix the local point set only. Outcome spaces, the number of outcomes and
the dimension of the state space are allowed to change afterwards.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Metric Finset
namespace FCI.Repair

variable {I : Type} {U : Finset I} {P : I → ℂ} {c : ℂ} {R B : ℝ}

theorem tagged (hr : 0 < R) (hb : 1 ≤ B)
    (hp : Function.Injective P) (hs : ∀ z ∈ U, P z ∈ closedBall c |R|) (m : I → ℕ) :
    ∃ K ≥ (0:ℝ), ∀ f : ℂ → ℂ, Differentiable ℂ f →
      ((∑ z ∈ U, m z * logWeight c R (P z)) - B) * ‖f c‖^2 ≤
        4 * exp (-(2*B)) * edge c R f +
        K * ∑ z ∈ U, ∑ j ∈ range (m z), ‖iteratedDeriv j f (P z)‖^2 := by
  classical
  let m' := Function.extend P m (fun _ => 0)
  have he (z : I) : m' (P z) = m z := hp.extend_apply ..
  have hs' : ∀ z ∈ U.image P, z ∈ closedBall c |R| := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    exact hs y hy
  obtain ⟨K,hK,h⟩ := jet_penalty hr hb hs' m'
  refine ⟨K,hK,fun f hf => ?_⟩
  simpa only [cost,sum_image hp.injOn,he] using h f hf

theorem uniform (hr : 0 < R) (hb : 1 ≤ B)
    (hp : Function.Injective P) (hs : ∀ z ∈ U, P z ∈ closedBall c |R|) (d : ℕ) :
    ∃ K ≥ (0:ℝ), ∀ m : I → ℕ, (∀ z ∈ U, m z ≤ d) →
      ∀ f : ℂ → ℂ, Differentiable ℂ f →
      ((∑ z ∈ U, m z * logWeight c R (P z)) - B) * ‖f c‖^2 ≤
        4 * exp (-(2*B)) * edge c R f +
        K * ∑ z ∈ U, ∑ j ∈ range (m z), ‖iteratedDeriv j f (P z)‖^2 := by
  classical
  let N := U → Fin (d+1)
  let t : N → I → ℕ := fun n z => if h : z ∈ U then n ⟨z,h⟩ else 0
  choose K hK hk using fun n => tagged hr hb hp hs (t n)
  refine ⟨∑ n, K n,sum_nonneg fun n _ => hK n,fun m hm f hf => ?_⟩
  let n : N := fun z => ⟨m z, Nat.lt_succ_of_le (hm _ z.property)⟩
  have he (z : I) (hz : z ∈ U) : t n z = m z := by simp [t,n,hz]
  have h := hk n f hf
  simp only [sum_congr rfl (fun z hz => congrArg (fun a : ℕ => (a:ℝ) * logWeight c R (P z)) (he z hz)),
    sum_congr rfl (fun z hz => congrArg (fun a => ∑ j ∈ range a, ‖iteratedDeriv j f (P z)‖^2)
      (he z hz))] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (single_le_sum (fun i _ => hK i) (mem_univ n))
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)))

end FCI.Repair
