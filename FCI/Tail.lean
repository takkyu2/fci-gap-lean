module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# The infinite odd-exchange tail and the periodisation budget

Both series in (13) are evaluated as infinite sums. The image estimate
is uniform in phases and applies once the shortest length is at least 64.
-/

@[expose] public section
noncomputable section

open Real Filter Topology

namespace FCI.Tail

def term (s k j : ℕ) : ℝ :=
  let z := s+2*j
  3/2 * (3*(z:ℝ)-1) * ((z:ℝ)+1)^k / 2^z

def p₁ (z : ℝ) : ℝ := 6*z^2+12*z+14
def p₂ (z : ℝ) : ℝ := 6*z^3+22*z^2+166/3*z+722/9

theorem tail_ident {s k : ℕ} (hs : 1 ≤ s) (p : ℝ → ℝ)
    (rec : ∀ z : ℝ, p z - p (z+2)/4 = 3/2*(3*z-1)*(z+1)^k)
    (hlim : Tendsto (fun n : ℕ => p n / 2^n) atTop (𝓝 0)) :
    HasSum (term s k) (p s / 2^s) := by
  let rem := fun j : ℕ => p (s+2*j : ℕ) / 2^(s+2*j)
  have h0 (j : ℕ) : 0 ≤ term s k j := by
    have hx : (1:ℝ) ≤ (↑(s+2*j) : ℝ) := by exact_mod_cast (show 1 ≤ s+2*j by omega)
    have ht : 0 ≤ 3*(↑(s+2*j):ℝ)-1 := by linarith
    unfold term
    dsimp
    positivity
  have he (j : ℕ) : term s k j = rem j - rem (j+1) := by
    unfold term rem
    dsimp
    rw [show s+2*(j+1) = s+2*j+2 by omega, pow_add (2:ℝ) (s+2*j) 2]
    rw [Nat.cast_add (s+2*j), Nat.cast_ofNat]
    rw [← rec]
    ring
  have hh : Tendsto rem atTop (𝓝 0) := by
    apply hlim.comp
    exact tendsto_atTop_mono (f := fun j : ℕ => j) (fun j => by omega) tendsto_id
  rw [hasSum_iff_tendsto_nat_of_nonneg h0]
  simp only [he, Finset.sum_range_sub']
  have he0 : rem 0 = p s / 2^s := by simp [rem]
  simpa only [he0, sub_zero] using (tendsto_const_nhds (x := rem 0)).sub hh

theorem tendsto₁ : Tendsto (fun n : ℕ => p₁ n / 2^n) atTop (𝓝 0) := by
  have ht (k : ℕ) := tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : 1 < (2:ℝ))
  have h := (((ht 2).const_mul 6).add ((ht 1).const_mul 12)).add ((ht 0).const_mul 14)
  simpa only [p₁, add_div, mul_div_assoc, pow_one, pow_zero, mul_one_div,
    mul_zero, add_zero] using h

theorem tendsto₂ : Tendsto (fun n : ℕ => p₂ n / 2^n) atTop (𝓝 0) := by
  have ht (k : ℕ) := tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : 1 < (2:ℝ))
  have h := ((((ht 3).const_mul 6).add ((ht 2).const_mul 22)).add
    ((ht 1).const_mul (166/3))).add ((ht 0).const_mul (722/9))
  simpa only [p₂, add_div, mul_div_assoc, pow_one, pow_zero, mul_one_div,
    mul_zero, add_zero] using h

theorem odd19 : HasSum (term 19 1) (301/65536) := by
  rw [show (301:ℝ)/65536 = p₁ 19 / 2^19 by norm_num [p₁]]
  exact tail_ident (by decide) p₁ (by intro; unfold p₁; ring) tendsto₁

theorem odd67 : HasSum (term 67 2) (p₂ 67 / 2^67) :=
  tail_ident (by decide) p₂ (by intro; unfold p₂; ring) tendsto₂

theorem high : 400 * ∑' n, term 67 2 n < 6 / 10^12 := by
  rw [odd67.tsum_eq]
  norm_num [p₂]

/-- Eight times the max-norm radius counts the images in that shell. -/
def images (n : ℕ) := 16*(n:ℝ)*exp (-64*(n:ℝ)^2)

theorem shell (n : ℕ) :
    images n ≤ 16 * ((n:ℝ) * (1/20^21)^n) := by
  have h3 : 20 < exp 3 := by
    have he := Real.exp_one_gt_d9
    rw [show (3:ℝ) = ↑(3:ℕ) * (1:ℝ) by norm_num, exp_nat_mul]
    exact lt_of_lt_of_le (by norm_num : (20:ℝ) < 2.7182818283^3)
      (pow_le_pow_left₀ (by norm_num) he.le 3)
  have h21 : 20^21 ≤ exp 63 := by
    rw [show (63:ℝ) = (21:ℕ) * (3:ℝ) by norm_num, exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) h3.le _
  have he : exp (-63) ≤ 1 / 20^21 := by
    rw [exp_neg, one_div]
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity) h21
  have hq : (n:ℝ) ≤ (n:ℝ)^2 := by
    exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n
  have hl : exp (-64 * (n:ℝ)^2) ≤ (1/20^21)^n :=
    calc
      _ ≤ exp (n * (-63)) := Real.exp_le_exp.mpr (by linarith [(Nat.cast_nonneg (α:=ℝ) n)])
      _ = exp (-63)^n := exp_nat_mul _ n
      _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le he _
  unfold images
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl (by positivity)) (by norm_num)

theorem periodization :
    Summable images ∧ ∑' n, images n < 1/10^20 := by
  have hr : ‖(1:ℝ)/20^21‖ < 1 := by norm_num
  have ht := (hasSum_coe_mul_geometric_of_norm_lt_one hr).mul_left 16
  have h := Summable.of_nonneg_of_le (fun n => by unfold images; positivity)
    shell ht.summable
  exact ⟨h, (hasSum_le shell h.hasSum ht).trans_lt (by norm_num)⟩

/-- Budget remaining after paying the exchange tails, trace-contraction error
and all 182 four-body channels. -/
theorem remaining {e eta : ℝ} (he : 0 ≤ e) (he' : e ≤ 1/10^20)
    (hη : eta ≤ 890020/1000000) :
    103567/1000000 ≤
      1-e-eta-((1+e)*(∑' n, term 19 1 n) + 400*(∑' n, term 67 2 n))
      -182/100000*(1+e)^2-161*e*(1+e) := by
  rw [odd19.tsum_eq]
  have hu : e^2 ≤ ((1:ℝ)/10^20)^2 := pow_le_pow_left₀ he he' _
  linarith [high]

end FCI.Tail
