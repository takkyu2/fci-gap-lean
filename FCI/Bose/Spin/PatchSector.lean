module

public import FCI.Bose.Spin.PatchMeter

/-!
# Stationary measurements compared sector by sector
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

theorem OnUnits.kernel (h : OnUnits t J A B) (hm : D*D = 2*J) (hs : 2 ≤ J)
    (ha : Conserves A.toLinearMap) (hb : Conserves B.toLinearMap)
    (hv : Canonical.spinCost t v = 0) :
    |Cooling.val A v| ≤ Cooling.val B v := by
  change |energy A.toLinearMap v| ≤ energy B.toLinearMap v
  rw [ha.energy_sum,hb.energy_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun k _ => ?_)
  by_cases he : slice k v = 0
  · simp [energy,he]
  have hk := ground_slice hv k
  exact h.sector (index_le hm hs hk he) hk

theorem OnUnits.final (h : OnUnits t J A B) (hb : Cooled b t J μ c C)
    (ha : Conserves A.toLinearMap) (he : Conserves B.toLinearMap)
    (w : I → Space D D) :
    |finalValue w b A| ≤ finalValue w b B :=
  (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => b.abs_compare
    (fun _ hv => h.kernel hb.filling (by have := hb.ready.size; omega) ha he (by rwa [← hb.twist])) (w i))

theorem final_total {U : Type} (s : Finset U) (X : U → EndC D D)
    (b : Station D D) (w : I → Space D D) :
    finalValue w b (∑ i ∈ s, X i) = ∑ i ∈ s, finalValue w b (X i) := by
  unfold finalValue
  rw [sum_comm (s := s)]
  refine sum_congr rfl fun i _ => ?_
  rw [Station.limit,map_sum]
  exact map_sum (b.gap.functional (Bridge.put _ (w i))) (fun j => Bridge.encode (X j)) s
end

section
variable {D J n : ℕ} [NeZero D] {t : Twist}
    {b : Station D D} {P : LocalRates} {m z a M R δ c C μ : ℝ}
    {A B Z : EndC D D} {v : Space D D} {I : Type} [Fintype I]

def SectorRead (t : Twist) (J : ℕ) (A Z : EndC D D) (δ M : ℝ) :=
  ∀ n ≤ J, ∀ v ∈ ground D D t n, ‖v‖ = 1 →
    |Net.offsetMean (ground D D t J) v A| ≤ δ + M*((J-(n:ℝ)) + Cooling.val Z v)

theorem SectorRead.terminal (h : SectorRead t J A Z δ M) (hb : Cooled b t J μ c C)
    (ha : Conserves A.toLinearMap) (he : Conserves Z.toLinearMap)
    {w : I → Space D D} (hw : ∑ i, ‖w i‖^2 = 1) :
    |finalValue w b A - Net.pairMean (ground D D t J) A| ≤
      δ + M*(finalValue w b (costOp D D J) + finalValue w b Z) := by
  let k := Net.pairMean (ground D D t J) A
  let U : EndC D D := A - (k:ℂ) • 1
  let T : EndC D D := (δ:ℂ) • 1 + (M:ℂ) • (costOp D D J + Z)
  have hk : OnUnits t J U T := by
    intro n hn v hv h1
    have hs : Bose.Dark t n v := hv
    have hh := h n hn v hv h1
    rw [Net.offsetMean,sub_apply,smul_apply,h1,one_pow,one_smul] at hh
    rw [show U = A - (k:ℂ) • 1 from rfl,val_sub,val_smul,val_one,h1,one_pow,mul_one]
    unfold T
    rw [val_add,val_smul,val_one,h1,one_pow,mul_one,val_smul,val_add,costOp_val,
      signed_sector J hs.sector,h1,one_pow,mul_one]
    exact hh
  have hi : Conserves (1:EndC D D).toLinearMap := fun _ => rfl
  have hu : Conserves U.toLinearMap := ha.sub (hi.smul _)
  have ht : Conserves T.toLinearMap := (hi.smul _).add (((debt_conserves D D J).add he).smul _)
  have hf := hk.final hb hu ht w
  have hd (v : Space D D) : b.limit U v = b.limit A v - k*‖v‖^2 := by
    rw [show U = A - (k:ℂ) • 1 from rfl,sub_eq_add_neg,b.add,b.neg,b.scale,
      b.mass,sub_eq_add_neg]
  simp only [finalValue,hd,T,b.add,b.scale,b.mass,sum_sub_distrib,
    sum_add_distrib,← mul_sum,hw,mul_one] at hf
  exact hf
end

section
variable {D J n : ℕ} [NeZero D] {t : Twist}
    {b : Station D D} {P : LocalRates} {m z a M R δ c C μ : ℝ}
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
end

end FCI.Bose.Spin.Patch
