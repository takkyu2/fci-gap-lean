module

public import FCI.Descent

/-!
# Removing the three-body loss from a finite-density estimate

Pair detection may use the three-body term on the right. Triple detection
uses only upper-band particles and the sampled repulsion as errors.
-/

@[expose] public section
noncomputable section
namespace FCI.Refill

variable {S : ℕ → Account → Prop} {b d d' : ℝ}

def TripleStep (S : ℕ → Account → Prop) (d : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ (K : ℝ) (m₀ : ℕ), 0 ≤ K ∧
    ∀ m ≥ m₀, ∀ p, S m p → ∃ q, S m q ∧
      q.energy ≤ p.energy + ε*p.energy ∧
      q.error ≤ p.error + ε*p.energy ∧
      q.deficit ≤ p.deficit - d*p.triple + K*p.error + ε*p.energy

theorem initial {Y : Account → ℝ} (hy : ∀ p, 0 ≤ Y p)
    {m₀ : ℕ} (h : ∀ m ≥ m₀, ∀ p, S m p → -b*p.energy ≤ p.deficit) :
    Bound S Y (-b) :=
  ⟨1,m₀,zero_lt_one,fun m hm p hp =>
    (h m hm p hp).trans (le_add_of_nonneg_right (by simpa using hy p))⟩

theorem TripleStep.convert (h : TripleStep S d) (hd : 0 < d)
    {k : ℝ} (hk : 0 < k) (hpair : Bound S allErrors k) :
    ∃ a ≥ 1, ∃ d' > 0, Step S Account.error a d' := by
  obtain ⟨C,m₀,hc,hC⟩ := hpair
  let α := d/C
  have hα : 0 < α := div_pos hd hc
  have heq : α*C = d := div_mul_cancel₀ _ hc.ne'
  refine ⟨1+α,le_add_of_nonneg_right hα.le,α*k,mul_pos hα hk,?_⟩
  intro ε he
  obtain ⟨K,m₁,hK,h₁⟩ := h ε he
  refine ⟨K+d,max m₀ m₁,add_nonneg hK hd.le,?_⟩
  intro m hm p hp
  obtain ⟨q,hq,he',hy,hx⟩ := h₁ m (le_of_max_le_right hm) p hp
  refine ⟨q,hq,he',hy,?_⟩
  have ht := mul_le_mul_of_nonneg_left (hC m (le_of_max_le_left hm) p hp) hα.le
  rw [allErrors,mul_add,← mul_assoc α C,heq] at ht
  linarith only [ht,hx]

/-- Both scales are chosen before the volume. The base estimate is a
one-sided, extensive charge bound on the auxiliary system. -/
theorem two_stage {m₀ : ℕ} (hb : 0 ≤ b)
    (h : ∀ m ≥ m₀, ∀ p, S m p → -b*p.energy ≤ p.deficit)
    (hd : 0 < d) (hp : Step S allErrors 1 d)
    (hd' : 0 < d') (ht : TripleStep S d') :
    ∃ k > 0, Bound S Account.error k := by
  have h₀ := initial (Y := allErrors) (fun p => add_nonneg p.error_nn p.triple_nn) h
  obtain ⟨k,hk,hk'⟩ := hp.positive le_rfl hd hb h₀
  obtain ⟨a,ha,r,hr,hs⟩ := ht.convert hd' hk hk'
  exact hs.positive ha hr hb (initial Account.error_nn h)

theorem uniform_comparison {m₀ : ℕ} (hb : 0 ≤ b)
    (h : ∀ m ≥ m₀, ∀ p, S m p → -b*p.energy ≤ p.deficit)
    (hd : 0 < d) (hp : Step S allErrors 1 d)
    (hd' : 0 < d') (ht : TripleStep S d') :
    ∃ C ≥ (1:ℝ), ∃ m₁, ∀ m ≥ m₁, ∀ p, S m p →
      p.energy ≤ C*(p.error + max p.deficit 0) := by
  obtain ⟨k,hk,C,m₁,hC,h₁⟩ := two_stage hb h hd hp hd' ht
  refine ⟨max 1 ((C+1)/k),le_max_left _ _,m₁,fun m hm p h' => ?_⟩
  have hx := le_max_left p.deficit 0
  have hy := le_max_right p.deficit 0
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (add_nonneg p.error_nn hy))
  rw [div_mul_eq_mul_div,le_div_iff₀ hk]
  linarith [h₁ m hm p h',p.error_nn,mul_nonneg hC.le hy]

end FCI.Refill
