module

public import FCI.PatchTerminal

/-!
# From a total squared signal threshold to a charge-resolved deviation bound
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

variable {U : Type} {s : Finset U} {Y : U → EndC D D} {f : U → Cell D D}
    {τ : ℝ}


omit [NeZero D] in
theorem small_reading (hv : ‖v‖ = 1) (ht : 0 < τ)
    (he : (∑ i ∈ s, ‖Y i v‖^2) ≤ τ^2*s.card) :
    |∑ i ∈ s, Cooling.val (Y i) v| ≤ τ*s.card := by
  have h₁ (i : U) : 2*τ*|Cooling.val (Y i) v| ≤ ‖Y i v‖^2 + τ^2 := by
    have hi := (Complex.abs_re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) v (Y i v))
    rw [hv,one_mul] at hi
    exact (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 2*τ)).trans
      (by linarith only [sq_nonneg (‖Y i v‖-τ)])
  have h₂ := sum_le_sum (s := s) (fun i _ => h₁ i)
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at h₂
  apply (abs_sum_le_sum_abs ..).trans
  apply le_of_mul_le_mul_left _ (show 0 < 2*τ by positivity)
  linarith only [h₂,he]

def Recorded (t : Twist) (J : ℕ) (s : Finset U) (Y : U → EndC D D) (Z : EndC D D)
    (τ M : ℝ) :=
  ∀ n < J, ∀ v ∈ ground D D t n, ‖v‖ = 1 → τ^2*s.card ≤ ∑ i ∈ s, ‖Y i v‖^2 →
    (s.card:ℝ) ≤ M*((J-(n:ℝ)) + Cooling.val Z v)

theorem Recorded.sector (h : SignalData P b t J P.ν m) (ha : Stretches P a)
    (hz : 1 ≤ z) (hm : z^2 ≤ m) (hy : ∀ i ∈ s, LocalTest (f i) z (Y i))
    (ht : 0 < τ) (hp : 0 ≤ M) (hn : ∀ v, 0 ≤ Cooling.val Z v)
    (hs : attenuation P.ν (√(2*(D+(D:ℝ))))*12 ≤ 48*τ)
    (hr : Recorded t J s (fun i => meter b t J (Y i)) Z τ M) :
    SectorRead t J (∑ i ∈ s, Y i) Z (48*τ*s.card) (48*M) := by
  intro n hh v hv h1
  have he : 0 ≤ (J:ℝ)-n+Cooling.val Z v :=
    add_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hh)) (hn v)
  have he' := mul_nonneg (show 0 ≤ 48*M by positivity) he
  rw [map_sum]
  rcases hh.eq_or_lt with rfl|h₀
  · refine (abs_sum_le_sum_abs ..).trans (le_add_of_le_of_nonneg ?_ he')
    rw [mul_comm _ (s.card:ℝ),← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun i hi => (meter_small h (hy i hi) hm hv).trans ?_
    rwa [h1,one_pow,mul_one]
  let A := fun i => meter b t J (Y i)
  have heq := sum_congr (s₁ := s) rfl (fun i hi => meter_value h (hy i hi) h₀ hv)
  rw [heq,← mul_sum,abs_mul,abs_of_pos (show (0:ℝ) < 48 by norm_num)]
  by_cases hu : τ^2*s.card ≤ ∑ i ∈ s, ‖A i v‖^2
  · have hk := hr n h₀ v hv h1 hu
    have hl : |∑ i ∈ s, Cooling.val (A i) v| ≤ (s.card:ℝ) := by
      refine (abs_sum_le_sum_abs ..).trans ?_
      have hi (i : U) (hi : i ∈ s) : |Cooling.val (A i) v| ≤ 1 := by
        refine (val_bound _ v).trans ?_
        rw [h1,one_pow,mul_one]
        exact (meter_tail h ha hz hm (hy i hi)).norm
      simpa only [sum_const,nsmul_eq_mul,mul_one] using sum_le_sum hi
    refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hl.trans hk) (by norm_num)
  · refine le_add_of_le_of_nonneg ?_ he'
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (small_reading h1 ht (le_of_not_ge hu)) (by norm_num)

end FCI.Box.Patch
