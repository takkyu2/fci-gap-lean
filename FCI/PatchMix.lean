module

public import FCI.PatchWeak

/-!
# Combining the cooling and stationary estimates on samples indexed by an embedding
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

def loss (P : LocalRates) (τ : ℝ) := (P.factor 0*12)^2/(4*(48*τ))

theorem loss_nn (P : LocalRates) (ht : 0 < τ) : 0 ≤ loss P τ := by unfold loss; positivity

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
  have hk := h.average hz (show (0:ℝ) ≤ 12 by norm_num) (fun x hx =>
    SqrtTail.of_support P.decay hz (hl x hx).supp (hl x hx).norm) (fun x hx => (hl x hx).symm)
    hw (show 0 < 48*τ by positivity)
  rw [average_total,final_total s _ h.mix.gap]
  simpa only [sum_map,card_map,he,loss] using hk

omit [NeZero D] in
theorem combine_cost {k E R X Y M a b : ℝ} (ht : 0 < τ) (hl : 1 ≤ z)
    (hn : 0 ≤ M) (hc : 0 ≤ a) (hd : 0 ≤ b) (hp : a+b ≤ E)
    (ha : |X-Y| ≤ 48*τ*k + loss P τ*z^16*a)
    (hb : |Y-R| ≤ 48*τ*k + 48*M*(b + c))
    (he : M*c ≤ τ*k) :
    |X-R| ≤ 144*τ*k + (loss P τ+48*M)*z^16*E := by
  have hm := loss_nn P ht
  have hz := one_le_pow₀ hl (n := 16)
  have hs := mul_le_mul_of_nonneg_left hp (show 0 ≤ (loss P τ+48*M)*z^16 by positivity)
  have hi := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hd hz)
    (show 0 ≤ 48*M by positivity)
  have hh := mul_nonneg (mul_nonneg (show 0 ≤ 48*M by positivity) (sq_nonneg (z^8))) hc
  rw [← pow_mul] at hh
  norm_num at hh
  have hf := mul_nonneg (mul_nonneg hm (zero_le_one.trans hz)) hd
  linarith only [abs_sub_le X Y R,ha,hb,hs,hi,he,hh,hf]

end FCI.Box.Patch
