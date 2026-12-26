module

public import FCI.Jensen

/-!
# A strict density margin from the spectator jets

The two rows of the jet table are used separately. The pair row needs
the extra zero from the vanishing triple. The assumption on orbital 1 is
a bound on its expectation in the conditional state, not in the initial state.
-/

@[expose] public section

open Real MeasureTheory Metric MeromorphicOn

namespace FCI

variable {ι : Type*} [Fintype ι]

/-- Local arithmetic. `d` is the mean density and `q` the orbital-1 contribution. -/
theorem jet_margin {p d q b : ℝ}
    (hq : q ≤ 29/100)
    (hrow : (p = 3 ∧ 2+4*d ≤ b) ∨ (p = 2 ∧ 1+4*d-q ≤ b)) :
    p + 1/100 + 4*(d-13/40) ≤ b := by
  rcases hrow with ⟨rfl, h⟩ | ⟨rfl,h⟩ <;> linarith

/-- A finite-radius sharpening of (N6). In the upper bound `B` one may
keep *all* lower-order terms up to the displayed envelope. -/
theorem spectator_density {c : ℂ} {R B p : ℝ} {S : Finset ℂ}
    {f : ι → ℂ → ℂ} {w : ι → ℝ} {m : ι → ℂ → ℝ} {d q : ℂ → ℝ}
    (hr : 0 < R) (hb : 1 ≤ B) (hS : ∀ z ∈ S, z ∈ closedBall c |R|)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hf : ∀ i, AnalyticOnNhd ℂ (f i) (closedBall c |R|)) (hc : ∀ i, f i c = 1)
    (hm : ∀ i, ∀ z ∈ S, m i z ≤ (divisor (f i) (closedBall c |R|) z : ℝ))
    (henv : ∀ z ∈ sphere c |R|, ∑ i, w i * ‖f i z‖^2 ≤ exp (2*B))
    (hq : ∀ z ∈ S, q z ≤ 29/100)
    (hrow : ∀ z ∈ S, (p = 3 ∧ 2+4*d z ≤ ∑ i, w i * m i z) ∨
      (p = 2 ∧ 1+4*d z-q z ≤ ∑ i, w i * m i z))
    (hlarge : B ≤ (p+1/100) * ∑ z ∈ S, logWeight c R z) :
    ∑ z ∈ S, d z * logWeight c R z ≤ 13/40 * ∑ z ∈ S, logWeight c R z := by
  have h := (spectator_jensen hr hb hS hw hs hf hc hm henv).trans hlarge
  have ha := Finset.sum_le_sum (s := S) (fun z hz =>
    show (p+1/100-4*(13/40)) * logWeight c R z + 4 * (d z * logWeight c R z)
        ≤ (∑ i, w i * m i z) * logWeight c R z from
      (by
        have ht := mul_le_mul_of_nonneg_right (jet_margin (hq z hz) (hrow z hz))
          (logWeight_nonneg hr.le (hS z hz))
        linarith))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at ha
  linarith

/-- Passing to the large radius in a way that allows different measurements
and different cardinalities at every radius. -/
theorem large_envelope {p : ℝ}
    {T : Type*} {l : Filter T} {B W scale : T → ℝ}
    (hpos : ∀ᶠ t in l, 0 < scale t)
    (hB : Filter.Tendsto (fun t => B t / scale t) l (nhds (p/2)))
    (hW : Filter.Tendsto (fun t => W t / scale t) l (nhds (1/2))) :
    ∀ᶠ t in l, 0 < W t ∧ B t ≤ (p+1/100)*W t := by
  have hi := hW.const_mul (p+1/100)
  have ha := Filter.Tendsto.eventually_lt hB hi (by linarith)
  have hb := hW.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  filter_upwards [ha, hb, hpos] with t ht he hs
  change 0 < W t / scale t at he
  rw [← mul_div_assoc] at ht
  exact ⟨(lt_div_iff₀ hs).mp he |>.trans_le' (by simp),
    (div_lt_div_iff_of_pos_right hs).mp ht |>.le⟩

end FCI
