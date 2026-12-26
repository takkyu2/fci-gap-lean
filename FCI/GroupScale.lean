module

public import FCI.LoadSum
public import Mathlib.Analysis.PSeries

/-!
# Grouping the independent local tests by their starting radii
-/

@[expose] public section
noncomputable section
open Finset Real
namespace FCI.Box
open Fock Cooling

variable {L H : ℕ} [NeZero L] [NeZero H] {V : Submodule ℂ (Space L H)}
    {x : Cell L H} {ν b : ℝ} {q n : ℕ} {A : EndC L H}

theorem UnitTest.group (h : UnitTest V x ν q A) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ d, SqrtTail x d ν (2*n) (((n:ℝ)^q)⁻¹) A := by
  obtain ⟨_,d,l,M,ha,hb⟩ := h
  have hs := ha.one
  let n := ⌊l⌋₊
  have hn : 1 ≤ n := Nat.floor_pos.mpr hs
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have ht : (n:ℝ) ≤ l := Nat.floor_le (zero_le_one.trans hs)
  refine ⟨n,hn,d,ha.mono ?_ ?_⟩
  · have he : l < (n:ℝ)+1 := Nat.lt_floor_add_one l
    linarith
  · rw [← one_div,le_div_iff₀ (pow_pos (zero_lt_one.trans_le hp) q)]
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans hp) ht _) ha.nn).trans hb

def squareScale (q : ℕ) : ℝ := 3*2^(q+8)
def scaleSum (q : ℕ) := 1 + squareScale q * ∑' n : ℕ, ((n:ℝ)^2)⁻¹

theorem scaleSum_pos (q : ℕ) : 0 < scaleSum q :=
  add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (by unfold squareScale; positivity) (tsum_nonneg fun _ => by positivity))

theorem scaled_size (hq : 10 ≤ q) (hn : 1 ≤ n) :
    (2*(n:ℝ))^(q+8) * (3*((n:ℝ)^q)⁻¹*((n:ℝ)^q)⁻¹) ≤
      squareScale q * ((n:ℝ)^2)⁻¹ := by
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hh := zero_lt_one.trans_le hp
  have he := pow_le_pow_right₀ hp (show q+8+2 ≤ q+q by omega)
  rw [pow_add _ (q+8),pow_add _ q q] at he
  rw [mul_pow,squareScale]
  field_simp
  linarith only [he]

theorem scale_sum (s : Finset ℕ) {q : ℕ} (hb : 0 ≤ b) :
    (∑ n ∈ s, b*(squareScale q*((n:ℝ)^2)⁻¹)) ≤ scaleSum q*b := by
  rw [← mul_sum,← mul_sum,mul_comm (scaleSum q)]
  refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_of_le zero_le_one
    (mul_le_mul_of_nonneg_left ?_ (by unfold squareScale; positivity))) hb
  exact (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).sum_le_tsum s
    (fun _ _ => by positivity)

end FCI.Box
