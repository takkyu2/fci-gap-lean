module

public import FCI.Refill
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# Finite-step charge comparison

Each application of a channel may require a larger box and a different
radius. We carry the old coefficient of the sample error into the choice of
the next radius. No lower bound on the input energy or probability is used.
-/

@[expose] public section
noncomputable section
namespace FCI.Refill

/-- Extensive expectations. The deficit is signed, including on mixtures.
The error can include the upper-band population as well as lattice samples. -/
structure Account where
  energy : ℝ
  deficit : ℝ
  error : ℝ
  triple : ℝ
  energy_nn : 0 ≤ energy
  error_nn : 0 ≤ error
  triple_nn : 0 ≤ triple

def allErrors (p : Account) := p.error + p.triple

variable {S : ℕ → Account → Prop} {Y : Account → ℝ} {b a d : ℝ}

/-- The loss in the signed deficit is the bulk gain. Both output energy
and output error may increase by ε times the input energy. -/
def Step (S : ℕ → Account → Prop) (Y : Account → ℝ) (a d : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (K : ℝ) (m₀ : ℕ), 0 ≤ K ∧
    ∀ m ≥ m₀, ∀ p, S m p → ∃ q, S m q ∧
      q.energy ≤ p.energy + ε*p.energy ∧
      Y q ≤ Y p + ε*p.energy ∧
      q.deficit ≤ a*p.deficit - d*p.energy + K*Y p + ε*p.energy

def Bound (S : ℕ → Account → Prop) (Y : Account → ℝ) (k : ℝ) :=
  ∃ (C : ℝ) (m₀ : ℕ), 0 < C ∧
    ∀ m ≥ m₀, ∀ p, S m p → k*p.energy ≤ p.deficit + C*Y p

theorem Step.increase (h : Step S Y a d)
    (ha : 1 ≤ a) (hd : 0 < d) (hb : 0 ≤ b)
    {k : ℝ} (hl : -b ≤ k) (hu : k ≤ 0) (hk : Bound S Y k) :
    Bound S Y (k+d/(2*a)) := by
  obtain ⟨C,m₀,hc,hC⟩ := hk
  have ha' : 0 < a := lt_of_lt_of_le zero_lt_one ha
  let ε := d / (2*(1+C+b))
  have he : 0 < ε := by unfold ε; positivity
  have he' : (1+C+b) * ε = d/2 := by
    unfold ε
    field_simp
  obtain ⟨K,m₁,hk',hK⟩ := h ε he
  refine ⟨(C+K)/a,max m₀ m₁,by positivity,?_⟩
  intro m hm p hp
  obtain ⟨q,hq,h₁,h₂,h₃⟩ := hK m (le_of_max_le_right hm) p hp
  have hx := hC m (le_of_max_le_left hm) q hq
  have he₀ := p.energy_nn
  have he₁ := mul_le_mul_of_nonpos_left h₁ hu
  have he₂ := mul_le_mul_of_nonneg_left h₂ hc.le
  have he₃ := mul_le_mul_of_nonneg_right hl (mul_nonneg he.le he₀)
  have he₄ := mul_le_mul_of_nonpos_right ha (mul_nonpos_of_nonpos_of_nonneg hu he₀)
  have he₅ := congrArg (fun x : ℝ => x*p.energy) he'
  field_simp
  linarith only [hx,h₃,he₁,he₂,he₃,he₄,he₅]

theorem Step.positive (h : Step S Y a d)
    (ha : 1 ≤ a) (hd : 0 < d) (hb : 0 ≤ b)
    (hbase : Bound S Y (-b)) : ∃ k > 0, Bound S Y k := by
  by_contra hn
  have ha' : 0 < a := by linarith
  have hr : 0 < d/(2*a) := by positivity
  have induction_bound (n : ℕ) : Bound S Y (-b+n*(d/(2*a))) := by
    induction n with
    | zero => simpa using hbase
    | succ n ih =>
      have hu : -b+(n:ℝ)*(d/(2*a)) ≤ 0 := le_of_not_gt (fun h' => hn ⟨_,h',ih⟩)
      have hh := h.increase ha hd hb
        (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) hr.le)) hu ih
      rwa [Nat.cast_succ,add_mul,one_mul,← add_assoc]
  obtain ⟨n,hn'⟩ := exists_nat_gt (b/(d/(2*a)))
  exact hn ⟨_,by linarith [(div_lt_iff₀ hr).mp hn'],induction_bound n⟩

end FCI.Refill
