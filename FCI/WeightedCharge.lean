module

public import FCI.BathCone

/-!
# Detector energy controlled by occupation, with no vacuum offset
-/

@[expose] public section
noncomputable section
open Finset Real
namespace FCI.Box
open Fock

variable {L H : ℕ} [NeZero L] [NeZero H] {P : Envelope}
    {x : Cell L H} {fs : Word L H} {f : Orb (Cell L H) → ℂ}

def localCount (r : ℝ) (x : Cell L H) (v : Space L H) :=
  ∑ i : Orb (Cell L H), decay r x i.1 * ‖ann i v‖^2

theorem localCount_nn (r : ℝ) (x : Cell L H) (v : Space L H) :
    0 ≤ localCount r x v :=
  sum_nonneg fun _ _ => mul_nonneg (decay_pos ..).le (sq_nonneg _)

theorem localCount_sum {r : ℝ} (hr : 0 < r) (v : Space L H) :
    ∑ x, localCount r x v ≤ volumeSum r * countIn univ v := by
  rw [countIn,mul_sum]
  simp only [localCount]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (decay_back hr _) (sq_nonneg _)

theorem mode_charge (hf : Rooted (2*P.r) P.C x f) (v : Space L H) :
    ‖mode f v‖^2 ≤ P.M * (P.C * localCount (2*P.r) x v) := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun i => √‖f i‖)
    (fun i => √‖f i‖*‖ann i v‖)
  simp only [← mul_assoc,← sq,sq_sqrt (norm_nonneg _),mul_pow] at h
  rw [mode_apply]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_smul]
  refine h.trans (mul_le_mul (P.rooted_sum hf) ?_
    (sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (sq_nonneg _)) P.Mpos.le)
  rw [localCount,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hf i) (sq_nonneg _)

def Envelope.detectorCost (P : Envelope) := (P.M^4)^2 * (P.M*P.C)

theorem Envelope.detectorCost_nn (P : Envelope) : 0 ≤ P.detectorCost :=
  mul_nonneg (sq_nonneg _) (mul_nonneg P.Mpos.le P.Cpos.le)

theorem Active.charge (ha : Active P x x fs) (hl : 0 < fs.length) (v : Space L H) :
    ‖word fs v‖^2 ≤ P.detectorCost * localCount (2*P.r) x v := by
  cases fs with
  | nil => simp at hl
  | cons f fs =>
    have hb := ha.bounded.tail.norm P.Mpos.le (mode f v)
    have hi := ha.length
    rw [List.length_cons] at hi
    have hw := hb.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ P.Mge (by omega : fs.length ≤ 4)) (norm_nonneg _))
    have hf := mode_charge (P := P) (or_self_iff.mp (ha.rows f (by simp))) v
    rw [word,LinearMap.comp_apply,norm_mode_word]
    refine (pow_le_pow_left₀ (norm_nonneg _) hw 2).trans ?_
    rw [mul_pow,Envelope.detectorCost,mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left hf (sq_nonneg _)

end FCI.Box
