module

public import FCI.DetectionEstimate

/-!
# Reduction of (Z) to the growth of the signed detector supremum
-/

@[expose] public section
noncomputable section
open Finset Module Real
namespace FCI.Box
open Fock Cooling Screen
variable {L H n N : ℕ} {t : Twist} {V : Submodule ℂ (Space L H)}
  {p : Pulse (Space L H)} {A : EndC L H} {v : Space L H} {a c γ : ℝ}
variable [NeZero L] [NeZero H] {x : Cell L H} {l m ν M ε : ℝ} {P : LocalRates}

def DemandBound (L H N : ℕ) [NeZero L] [NeZero H] (t : Twist) (ν : ℝ) (q : ℕ) (B : ℝ) :=
  ∀ n < N, demand (ground L H t N) (ground L H t n) ν q ≤ B*(N-(n:ℝ))

omit [NeZero L] [NeZero H] in
theorem deviation_coarse (hd : finrank ℂ V = 3) (v : Space L H) (A : EndC L H) :
    |deviation V v A| ≤ 2*‖A‖*‖v‖^2 := by
  rw [deviation,sub_apply,smul_apply,smul_eq_mul,← mean3_re]
  refine (abs_sub ..).trans ?_
  have hh := (Complex.abs_re_le_norm (mean3 V A)).trans (mean3_bound hd A)
  rw [abs_mul,abs_of_nonneg (sq_nonneg ‖v‖)]
  have he : |expectation v A| ≤ ‖A‖*‖v‖^2 := val_bound A v
  linarith only [he,mul_le_mul_of_nonneg_left hh (sq_nonneg ‖v‖)]

def LocalRates.zCost (P : LocalRates) (q : ℕ) (B F : ℝ) :=
  P.sensorCost*(1+P.shift)^q*B + 2*F

theorem LocalRates.zCost_nn (P : LocalRates) (q : ℕ) {B F : ℝ} (hb : 0 ≤ B) (hf : 0 ≤ F) :
    0 ≤ P.zCost q B F := by
  have hs := P.shift_pos
  have hp := P.sensorCost_pos
  unfold LocalRates.zCost
  positivity

theorem SignalData.hole_test {q : ℕ} {B F : ℝ} (b : SignalData P p t N ν m)
    (hb : 0 ≤ B) (hf : 0 ≤ F) (hm : 0 ≤ m) (hvol : L*(H:ℝ) ≤ F*m^2)
    (h : DemandBound L H N t ν q B) : HoleTest L H N t (q+4) (P.zCost q B F) := by
  intro n hn v hv l hl M hM Y hy
  have hk : 1 ≤ (N:ℝ)-n := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (show 1+n ≤ N by omega)
  have hw : 0 < (N:ℝ)-n := zero_lt_one.trans_le hk
  have hs := P.shift_pos
  have hp := P.sensorCost_pos
  rw [LocalRates.zCost,add_mul,add_mul,add_mul,add_mul]
  rcases le_total (l^2) m with he|he
  · apply le_add_of_le_of_nonneg _ (by positivity)
    refine (b.estimate hn hv hl he hM hy q).trans ?_
    have hu := (demand_bounds (ground L H t N) (ground L H t n) ν q).1
    have ht := pow_le_pow_left₀ (show 0 ≤ l+P.shift by positivity)
      (show l+P.shift ≤ (1+P.shift)*l by
        linarith only [le_mul_of_one_le_right hs.le hl]) q
    refine (mul_le_mul_of_nonneg_right (mul_le_mul
      (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ P.sensorCost*l^4*M))
      (h n hn) hu (by positivity)) (sq_nonneg ‖v‖)).trans_eq ?_
    rw [mul_pow,pow_add]
    ring
  · apply le_add_of_nonneg_of_le (by positivity)
    have hc : ‖∑ x, Y x‖ ≤ L*(H:ℝ)*M := by
      refine (norm_sum_le ..).trans ?_
      simpa [Cell] using (sum_le_sum fun x (_ : x ∈ univ) => (hy x).2)
    have ht : L*(H:ℝ) ≤ F*l^(q+4) := by
      refine hvol.trans (mul_le_mul_of_nonneg_left ?_ hf)
      have hh := pow_le_pow_left₀ hm he 2
      rw [← pow_mul] at hh
      exact hh.trans (pow_le_pow_right₀ hl (by omega))
    refine (deviation_coarse (ground_three b.physical t) v _).trans ?_
    have hh := hc.trans (mul_le_mul_of_nonneg_right ht hM)
    have hu := hh.trans (le_mul_of_one_le_left (by positivity) hk)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2))
      (sq_nonneg ‖v‖)).trans_eq (by ring)

end FCI.Box
