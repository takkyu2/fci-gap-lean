module

public import FCI.Bose.Cap.Near

/-!
# Fixing all auxiliary parameters uniformly before volume, twist, and charge
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Cap
open Box MeasureTheory Canonical Hol
variable {L H K n m : ℕ} {t s : Twist} {v w : Full L H K}

structure Design where
  P : Envelope
  a : ℝ
  c : ℕ
  R : ℝ
  minimum : ℕ
  fit : ∀ (L H : ℕ) [NeZero L] [NeZero H] (t : Twist), Fit P L H t
  fund : Funded (loadCap P) a c
  nonneg : 0 ≤ R
  attenuate : (c:ℝ)^2*exp (-P.r*R) ≤ 1
  small : tail P c R ≤ 1/100
  wrap : ∀ (L H : ℕ) [NeZero L] [NeZero H], minimum ≤ L → minimum ≤ H →
    ∀ z, 99/100 * Canonical.wrapped L H (1/8192) z ≤ 1
  reserve : ∀ (L H : ℕ) [NeZero L] [NeZero H], minimum ≤ L → minimum ≤ H →
    ∀ K n : ℕ, n+1 < K → ∀ t : Twist, ∀ v : Full L H K, Below n v →
      1/25 * contact t v + twiceHit t v - 3/4*Canonical.near t v ≤ ‖fullOp t v‖^2

theorem radius_exists (P : Envelope) (c : ℕ) :
    ∃ R : ℝ, 0 ≤ R ∧ (c:ℝ)^2*exp (-P.r*R) ≤ 1 ∧ tail P c R ≤ 1/100 := by
  have hd (r : ℝ) (hr : 0 < r) : Tendsto (fun x : ℝ => exp (-r*x)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hr))
  have h₁ : Tendsto (fun x : ℝ => (c:ℝ)^2*exp (-P.r*x)) atTop (𝓝 0) := by
    simpa using (hd P.r P.pos).const_mul ((c:ℝ)^2)
  have h₂ : Tendsto (tail P c) atTop (𝓝 0) := by
    unfold tail
    simpa only [mul_zero,zero_mul] using ((hd (1/2) (by norm_num)).const_mul (tailC P c)).mul_const (2*volumeSum (1/2))
  exact ((eventually_ge_atTop (0:ℝ)).and ((h₁.eventually (ge_mem_nhds zero_lt_one)).and
    (h₂.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/100))))).exists

theorem design_exists : Nonempty Design := by
  obtain ⟨P,hP⟩ := fit_exists
  obtain ⟨a,c,hc⟩ := choose_fund (loadCap P)
  obtain ⟨R,hR,he,ha⟩ := radius_exists P c
  obtain ⟨m₁,h₁⟩ := Canonical.wrapped_le
  obtain ⟨m₂,h₂⟩ := Canonical.square_reserve
  exact ⟨⟨P,a,c,R,m₁+m₂,hP,hc,hR,he,ha,fun L H _ _ hl hh => h₁ L H (by omega) (by omega),
    fun L H _ _ hl hh => h₂ L H (by omega) (by omega)⟩⟩

def design := Classical.choice design_exists

theorem Limited.below {ι : Type} [Fintype ι] {c : ℕ} {v : Ket ι K} (hv : Limited c v) :
    Below (Fintype.card ι*c) v := by
  intro s hs
  by_contra he
  have ht : count s ≤ ∑ _i : ι, c := sum_le_sum fun i _ => hv s he i
  simp only [sum_const,card_univ,smul_eq_mul] at ht
  exact hs.not_ge ht

end FCI.Bose.Cap
