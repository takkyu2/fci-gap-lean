module

public import FCI.ScreenCost
public import FCI.FadeWord

/-!
# Smooth physical attenuation loses only a Dirichlet error

Use the multiplier 1 − f², rather than 1 − f. The term linear in the
difference of f is absorbed into the reduction at the centre.
-/

@[expose] public section
noncomputable section
open Finset Real
namespace FCI.Box.Screen
open Fock

variable {L H : ℕ} [NeZero L] [NeZero H] {r : ℝ} {P : Envelope}
    {f : Cell L H → ℝ} {x : Cell L H} {fs : Word L H}

def slope (r : ℝ) (f : Cell L H → ℝ) (x : Cell L H) :=
  ∑ y, decay r x y * |f x-f y|

theorem slope_nn (r : ℝ) (f : Cell L H → ℝ) (x : Cell L H) : 0 ≤ slope r f x :=
  sum_nonneg fun _ _ => mul_nonneg (decay_pos ..).le (abs_nonneg _)

theorem slope_sq (hr : 0 < r) (f : Cell L H → ℝ) (x : Cell L H) :
    slope r f x ^ 2 ≤ volumeSum r * fee r f x := by
  have h := sum_mul_sq_le_sq_mul_sq univ
    (fun y => √(decay r x y)) (fun y => √(decay r x y) * |f x-f y|)
  simp only [← mul_assoc,← sq,sq_sqrt (decay_pos ..).le,mul_pow,sq_abs] at h
  exact h.trans (mul_le_mul_of_nonneg_right (decay_sum hr x) (fee_nn ..))

theorem transmit_diff {u v : ℝ} (h : 0 ≤ u) :
    |(1-v^2)-(1-u^2)| ≤ 2*u*|u-v| + (u-v)^2 := by
  rw [show (1-v^2)-(1-u^2) = 2*u*(u-v)-(u-v)^2 by ring]
  apply (abs_sub ..).trans
  rw [abs_mul,abs_of_nonneg (mul_nonneg (by norm_num) h),abs_of_nonneg (sq_nonneg (u-v))]

theorem row_cost (hf : ∀ y, f y ∈ Set.Icc (0:ℝ) 1) {a : Orb (Cell L H) → ℂ}
    (ha : Rooted (2*P.r) P.C x a) :
    ∑ i, |transmit f i - (1-f x^2)| * ‖a i‖ ≤
      2*P.C * (2*f x*slope P.r f x + fee P.r f x) := by
  rw [Fintype.sum_prod_type,slope,fee,mul_sum,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun y _ => ?_
  have he (i : Fin 2) : |transmit f (y,i) - (1-f x^2)| * ‖a (y,i)‖ ≤
      (2*f x*|f x-f y|+(f x-f y)^2) * (P.C * decay P.r x y) := by
    have hp := (hf x).1
    exact mul_le_mul (transmit_diff hp)
      ((ha _).trans (mul_le_mul_of_nonneg_left (decay_mono (by linarith [P.pos]) _ _) P.Cpos.le))
      (norm_nonneg _) (by positivity)
  rw [Fin.sum_univ_two]
  linarith only [he 0,he 1]

def weightCost (P : Envelope) := wordPrice P.M 4 * (2*P.C)
def lossCost (P : Envelope) :=
  4 * weightCost P ^ 2 * volumeSum P.r + 2 * weightCost P * P.M^4

theorem weightCost_nn (P : Envelope) : 0 ≤ weightCost P :=
  mul_nonneg (price_nn _ P.Mpos.le) (mul_nonneg (by norm_num) P.Cpos.le)

theorem lossCost_nn (P : Envelope) : 0 ≤ lossCost P := by
  have := weightCost_nn P
  have := volumeSum_pos P.r
  unfold lossCost
  positivity

theorem loss_word (hf : ∀ y, f y ∈ Set.Icc (0:ℝ) 1)
    (ha : Active P x x fs) (hl : 0 < fs.length) (v : Space L H) :
    qword (faded (transmit f) fs) v ≤ (1-f x^2) * qword fs v +
      lossCost P * fee P.r f x * ‖v‖^2 := by
  have ht : 1 - f x^2 ∈ Set.Icc (0:ℝ) 1 := transmit_ok hf (x,0)
  have hd : 0 ≤ 2*P.C * (2*f x*slope P.r f x + fee P.r f x) :=
    mul_nonneg (mul_nonneg (by norm_num) P.Cpos.le) (add_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (hf x).1) (slope_nn ..)) (fee_nn ..))
  have hs := (ha.bounded.faded_bound (transmit_ok hf)).norm P.Mpos.le v
  rw [show (faded (transmit f) fs).length = fs.length by simp [faded]] at hs
  apply loss_price ht.1 (norm_nonneg _) (fee_nn ..) (weightCost_nn P) (norm_nonneg _)
    (hs.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ P.Mge ha.length) (norm_nonneg _)))
    (slope_sq P.pos f x)
  have he := fade_word_diff P.Mge hd (transmit_ok hf) (fun _ => ht) ha.bounded
    (fun a hx => row_cost (P := P) hf (or_self_iff.mp (ha.rows a hx))) v
  apply (norm_le_norm_sub_add _ (word (faded (fun _ => 1-f x^2) fs) v)).trans
  rw [add_comm]
  refine add_le_add (fade_norm fs hl ht v) (he.trans ?_)
  rw [weightCost,mul_assoc (wordPrice P.M 4)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (price_bound P.Mge ha.length) hd) (norm_nonneg _)

end FCI.Box.Screen
