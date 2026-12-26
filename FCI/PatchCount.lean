module

public import FCI.PatchMix

/-!
# Conditional comparison of the implanted states to their common large-box reference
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

variable {U : Type} {s : Finset U} {Y : U → EndC D D} {f : U ↪ Cell D D}
    {τ : ℝ} {w : I → Space D D}

structure Reading (b : Pulse (Space D D)) (t : Twist) (J : ℕ) (f : U ↪ Cell D D)
    (s : Finset U) (Y : U → EndC D D) (Z : EndC D D) (z τ M : ℝ) : Prop where
  tests : ∀ i ∈ s, LocalTest (f i) z (Y i)
  conserves : Conserves Z.toLinearMap
  pos : ∀ v, 0 ≤ Cooling.val Z v
  record : Recorded t J s (fun i => meter b t J (Y i)) Z τ M

theorem Reading.initial (e : Reading b t J f s Y Z z τ M)
    (h : SignalData P b t J P.ν m) (ha : Stretches P a) (hb : Cooled b t J μ c C)
    (hz : 1 ≤ z) (hm : z^2 ≤ m) (ht : 0 < τ) (hp : 0 ≤ M)
    (hs : attenuation P.ν (√(2*(D+(D:ℝ))))*12 ≤ 48*τ)
    (hw : ∑ i, ‖w i‖^2 = 1) (he : M*finalValue w b Z ≤ τ*s.card)
    (hr : averageValue w b.rate + finalValue w b (costOp D D J) ≤ R) :
    |averageValue w (∑ i ∈ s, Y i) - thirdMean (ground D D t J) (∑ i ∈ s, Y i)| ≤
      144*τ*s.card + (loss P τ+48*M)*z^16*R := by
  have hf : Supported univ 0 (∑ i ∈ s, Y i) := .sum
    (fun i hi => (e.tests i hi).supp.mono (subset_univ _))
  have hu := (e.record.sector h ha hz hm e.tests ht hp e.pos hs).terminal
    hb hf.conserves e.conserves hw
  exact combine_cost ht hz hp (sum_nonneg fun i _ => b.rate_nn (w i))
    (sum_nonneg fun i _ => (hb.relax.loss hb.gap hb.filling (w i)).1) hr
    (cool_diff h.localMix hz ht e.tests hw) hu he

theorem Reading.count (e : Reading b t J f s Y Z z τ M)
    (h : SignalData P b t J P.ν m) (ha : Stretches P a) (hb : Cooled b t J μ c C)
    (hz : 1 ≤ z) (hm : z^2 ≤ m) (ht : 0 < τ) (hp : 0 ≤ M)
    (hs : attenuation P.ν (√(2*(D+(D:ℝ))))*12 ≤ 48*τ)
    {u : I → Space D D} (hw : ∑ i, ‖w i‖^2 = 1) (hu : ∑ i, ‖u i‖^2 = 1)
    (he : M*finalValue w b Z ≤ τ*s.card) (he' : M*finalValue u b Z ≤ τ*s.card)
    (hr : averageValue w b.rate + finalValue w b (costOp D D J) ≤ R)
    (hr' : averageValue u b.rate + finalValue u b (costOp D D J) ≤ R)
    (hd : ∀ i ∈ s, 768*τ ≤ averageValue w (Y i) - averageValue u (Y i)) :
    τ*s.card ≤ (loss P τ+48*M)*z^16*R := by
  have h₁ := (abs_le.mp (e.initial h ha hb hz hm ht hp hs hw he hr)).2
  have h₂ := (abs_le.mp (e.initial h ha hb hz hm ht hp hs hu he' hr')).1
  have h₃ := sum_le_sum hd
  rw [sum_const,nsmul_eq_mul,sum_sub_distrib] at h₃
  rw [average_total] at h₁ h₂
  linarith only [h₁,h₂,h₃,mul_nonneg ht.le (Nat.cast_nonneg s.card)]

end FCI.Box.Patch
