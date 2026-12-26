module

public import FCI.Subbox

/-!
# Uniform choice of a dyadic side and the logarithmic information scale
-/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open Fock _root_.FCI.Frame Jets Harmonic

variable {L H : ℕ}

namespace Motion

open Matrix
variable [NeZero L] [NeZero H] (θ : Twist) (u v z : ℂ)

open Flow Cooling Screen MetricPath Routing

set_option exponentiation.threshold 4096

variable {ι : Type} {s : Finset ι} {b B : ℕ} {x y : ι → Point} {c : Cell L H}

variable {K : ℝ} {M j : ℕ}

def coverSize (K : ℝ) : ℕ := ⌈K⌉₊*(128*2^1024)

theorem cover_pos (hk : 1 ≤ K) : 0 < coverSize K := by
  have : 0 < K := by linarith
  unfold coverSize
  positivity

structure Chart (L H M B : ℕ) : Prop extends Fits L H B where
  large : 32768 ≤ B
  many : M ≤ B
  cover : max L H ≤ M*B^1024

omit [NeZero L] [NeZero H] in
theorem dyadic_box (K : ℝ) (A : ℕ) :
    ∃ m₀ : ℕ, ∀ {L H : ℕ}, m₀ ≤ min L H → (max L H:ℕ) ≤ K*(min L H:ℕ) →
      ∃ j : ℕ, A ≤ 2^j ∧ Chart L H (coverSize K) (2^j) := by
  let T := 32768+A+coverSize K
  refine ⟨128*(2*T)^1024,?_⟩
  intro L H hm ha
  have ht : 1 ≤ 2*T := by unfold T; omega
  have h₁ : (2*T)^1024 ≤ (min L H)/128 := (Nat.le_div_iff_mul_le (by decide)).mpr (by rwa [mul_comm])
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near ((one_le_pow₀ ht).trans h₁)
    (by decide +kernel : 1 < (2:ℕ)^1024)
  have he (k : ℕ) : ((2:ℕ)^1024)^k = (2^k)^1024 := by
    rw [← pow_mul,mul_comm, pow_mul]
  rw [he] at hj
  rw [he,pow_succ 2 j,mul_pow] at hj'
  have h₂ : T ≤ 2^j := by
    by_contra! h'
    have hh := Nat.pow_le_pow_left (show 2^j*2 ≤ 2*T by omega) 1024
    rw [mul_pow] at hh
    exact hj'.not_ge (hh.trans h₁)
  have h₃ : 128*(2^j)^1024 ≤ min L H := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le (by decide)).mp hj
  have h₄ : min L H < 128*2^1024*(2^j)^1024 := by
    have hh := (Nat.div_lt_iff_lt_mul (by decide : (0:ℕ) < 128)).mp hj'
    rw [mul_comm _ 128, mul_comm (((2:ℕ)^j)^1024),← mul_assoc] at hh
    exact hh
  have ha' : max L H ≤ ⌈K⌉₊ * min L H := by
    exact_mod_cast ha.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil K) (by positivity))
  unfold T at h₂
  obtain ⟨hl,hh⟩ := le_min_iff.mp h₃
  refine ⟨j,by omega,⟨⟨by positivity,hl,hh⟩,by omega,by omega,?_⟩⟩
  unfold coverSize
  rw [mul_assoc]
  exact ha'.trans (Nat.mul_le_mul_left _ h₄.le)

omit [NeZero L] [NeZero H] in
theorem Chart.volume (h : Chart L H M B) : 2*L*H ≤ B^2051 := by
  have hh := h.large
  have hm := h.cover.trans (Nat.mul_le_mul_right _ h.many)
  refine (Nat.mul_le_mul (Nat.mul_le_mul (by omega : 2 ≤ B)
    ((le_max_left ..).trans hm)) ((le_max_right ..).trans hm)).trans_eq ?_
  rw [← pow_succ',← pow_succ',← pow_add]

theorem Chart.info (h : Chart L H M (2^j)) :
    1 ≤ j ∧ 1/2100 * log ((L:ℝ)*H) ≤ j := by
  have ht := h.large
  have hj : 1 ≤ j := by
    by_contra! he
    obtain rfl : j = 0 := by omega
    norm_num at ht
  have hl : (L:ℝ)*H ≤ ((2:ℝ)^j)^2051 := by
    exact_mod_cast (show L*H ≤ ((2:ℕ)^j)^2051 by have hh := h.volume; rw [mul_assoc] at hh; omega)
  have hh := log_le_log (mul_pos (Nat.cast_pos.mpr (NeZero.pos L)) (Nat.cast_pos.mpr (NeZero.pos H))) hl
  rw [log_pow,log_pow,Nat.cast_ofNat] at hh
  have hx : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  exact ⟨hj,by linarith only [hh,mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) j),
    Nat.cast_nonneg (α := ℝ) j]⟩

omit [NeZero L] [NeZero H] in
theorem Chart.slow {l : ℝ} {q : ℕ} (h : Chart L H M B) (hl : 1 ≤ l)
    (hq : 2048*2051 ≤ q) (hs : l^q ≤ 2*L*(H:ℝ)) : l^2048 ≤ B := by
  apply le_of_pow_le_pow_left₀ (by decide : (2051:ℕ) ≠ 0) (by positivity)
  rw [← pow_mul]
  exact (pow_le_pow_right₀ hl hq).trans (hs.trans (by exact_mod_cast h.volume))

end Motion
end FCI.Box
