module

public import FCI.Bose.Spin.PatchSector

/-!
# From stationary samples to a charge and perimeter bound
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin.Patch
open Box _root_.FCI.Frame Cooling Fock Screen Harmonic Box.Patch
open scoped Fin.CommRing

section
variable {D J n : ℕ} [NeZero D] {t : Twist}
    {b : Station D D} {P : LocalRates} {m z a M R δ c C μ : ℝ}
    {A B Z : EndC D D} {v : Space D D} {I : Type} [Fintype I]

variable {U : Type} {s : Finset U} {Y : U → EndC D D} {f : U ↪ Cell D D}
    {τ : ℝ} {w : I → Space D D}

theorem cool_diff (h : LocalCooling P b) (hz : 1 ≤ z) (ht : 0 < τ)
    (hy : ∀ i ∈ s, LocalTest (f i) z (Y i)) (hw : ∑ i, ‖w i‖^2 = 1) :
    |averageValue w (∑ i ∈ s, Y i) - finalValue w b (∑ i ∈ s, Y i)| ≤
      48*τ*s.card + loss P τ*z^16*averageValue w b.rate := by
  let A := Function.extend f Y (fun _ => 0)
  have he (i : U) : A (f i) = Y i := f.injective.extend_apply ..
  have hl (x : Cell D D) (hx : x ∈ s.map f) : LocalTest x z (A x) := by
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    rw [he]
    exact hy i hi
  have hk := LocalCooling.average h hz (show (0:ℝ) ≤ 12 by norm_num) (fun x hx =>
    SqrtTail.of_support P.decay hz (hl x hx).supp (hl x hx).norm) (fun x hx => (hl x hx).symm)
    hw (show 0 < 48*τ by positivity)
  rw [average_total,final_total s _ b]
  simpa only [sum_map,card_map,he,Box.Patch.loss] using hk
end

section
variable {D J n : ℕ} [NeZero D] {t : Twist}
    {b : Station D D} {P : LocalRates} {m z a M R δ c C μ : ℝ}
    {A B Z : EndC D D} {v : Space D D} {I : Type} [Fintype I]

variable {U : Type} {s : Finset U} {Y : U → EndC D D} {f : U ↪ Cell D D}
    {τ : ℝ} {w : I → Space D D}

structure Reading (b : Station D D) (t : Twist) (J : ℕ) (f : U ↪ Cell D D)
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
    |averageValue w (∑ i ∈ s, Y i) - Net.pairMean (ground D D t J) (∑ i ∈ s, Y i)| ≤
      144*τ*s.card + (loss P τ+48*M)*z^16*R := by
  have hf : Supported univ 0 (∑ i ∈ s, Y i) := .sum
    (fun i hi => (e.tests i hi).supp.mono (subset_univ _))
  have hu := (e.record.sector h ha hz hm e.tests ht hp e.pos hs).terminal
    hb hf.conserves e.conserves hw
  exact combine_cost ht hz hp (sum_nonneg fun i _ => by rw [Station.rate,val_read]; exact b.actual.rate_nn _)
    (sum_nonneg fun i _ => hb.loss (w i)) hr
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
end

end FCI.Bose.Spin.Patch
