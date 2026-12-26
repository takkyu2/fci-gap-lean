module

public import FCI.Bose.Canonical.Gaussian

/-!
# Occupation estimates at every torus sample
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Twist} {x y z u : ℂ}
variable {v : Full L H K}
open JetSeries Radial

theorem gram_diag {ι : Type*} [Fintype ι] (b : ℂ → ι → ℂ) (a : ι → ℝ) (x : ℂ) :
    (gram b a (x,x)).re = ∑ i, a i * ‖b x i‖^2 := by
  simp only [gram,Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_mul,
    ← Complex.ofReal_sum,Complex.ofReal_re]

theorem pristine_diag {ι : Type*} [Fintype ι] (b : ℂ → ι → ℂ) (x : ℂ) :
    (pristine b (x,x)).re = ∑ i, ‖b x i‖^2 := by
  simp only [pristine,kernel,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_sum,Complex.ofReal_re]

theorem short_sample :
    ∃ m₀ : ℕ, ∀ L H : ℕ, ∀ [NeZero L] [NeZero H], m₀ ≤ L → m₀ ≤ H →
      ∀ t : Twist, ∀ x : ℂ, Short (probe L H t x) := by
  obtain ⟨r,hr⟩ := eventually_atTop.mp ((vanishing 0 0).eventually_lt_const
    (show (0:ℝ) < 1/100 by norm_num))
  refine ⟨r,fun L H _ _ hl hh t x => ?_⟩
  obtain ⟨a,ha,he⟩ := (window L H t).expansion
  rw [Short,← pristine_diag,he,gram_diag]
  trans ∑ i, ‖basis L H t x i‖^2
  · exact sum_le_sum fun i _ => mul_le_of_le_one_left (sq_nonneg _) (ha i).2
  rw [← pristine_diag]
  have h := (Complex.re_le_norm _).trans (base_bound hl hh t x x)
  simp only [carrier_self,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_div,
    exp_zero,mul_one,Complex.sub_re,Complex.one_re] at h
  linarith only [h,hr r le_rfl]

def Sampled (L H : ℕ) (t : Twist) := ∀ x : ℂ, Short (probe L H t x)

theorem row_occupation {t : Twist} (hs : Sampled L H t) (hn : n < K) (hv : Below n v) (x : ℂ) :
    ‖row L H K t x v‖^2 ≤ 21/20 * ‖v‖^2 + 2 * mass t v x := by
  rw [mass,removed,hitAt,pair_hit]
  exact occupation (hs x) ((hv.mode _).free hn)

theorem row_pair_bound {t : Twist} (hs : Sampled L H t) (hn : n < K) (hv : Below n v) (x y : ℂ) :
    ‖row L H K t x (row L H K t y v)‖^2 ≤
      11/5 * ‖v‖^2 + 31/10 * (mass t v x + mass t v y) := by
  simp only [mass,removed,hitAt,pair_hit]
  exact den_pair (hs x) (hs y) hn hv

end FCI.Bose.Canonical
