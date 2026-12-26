module

public import FCI.HoleTest

/-!
# Summing the shell losses without a volume factor
-/

@[expose] public section
noncomputable section
open Real Filter Topology
namespace FCI.Box

variable {ν l M B U : ℝ} {d : ℕ} {f : ℕ → ℝ}

theorem attenuation_gap (h : 0 < ν) : 0 < 1-attenuation ν 1 :=
  sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))

theorem infinite_steps (hv : 0 < ν) (hb : 0 ≤ B)
    (hz : f 0 = 0) (hf : Tendsto f atTop (𝓝 U))
    (he : ∀ n : ℕ, |f (n+1)-f n| ≤ B*attenuation ν n) :
    |U| ≤ B/(1-attenuation ν 1) := by
  let C := B/(1-attenuation ν 1)
  have hc := div_nonneg hb (attenuation_gap hv).le
  have hk : C*(1-attenuation ν 1) = B := div_mul_cancel₀ _ (attenuation_gap hv).ne'
  have hi (n : ℕ) : |f n| + C*attenuation ν n ≤ C := by
    induction n with
    | zero => simp [hz,attenuation]
    | succ n ih =>
      rw [Nat.cast_succ,attenuation_add]
      have hu := (abs_sub_abs_le_abs_sub _ _).trans (he n)
      linarith only [ih,hu,congrArg (· * attenuation ν n) hk]
  exact le_of_tendsto hf.abs (Eventually.of_forall fun n =>
    (le_add_of_nonneg_right (mul_nonneg hc (attenuation_pos ..).le)).trans (hi n))

def holeFactor (ν : ℝ) (d : ℕ) := 2*momentTime ν 1 d / (1-attenuation (ν/2) 1)

theorem holeFactor_nn (h : 0 < ν) (d : ℕ) : 0 ≤ holeFactor ν d :=
  div_nonneg (mul_nonneg (by norm_num) (momentTime_nn h zero_le_one _))
    (attenuation_gap (half_pos h)).le

theorem hole_shells (hv : 0 < ν) (hl : 1 ≤ l) (hm : 0 ≤ M) (hb : 0 ≤ B)
    (hd : 0 < d) (hz : f 0 = 0) (hf : Tendsto f atTop (𝓝 U))
    (he : ∀ n : ℕ, |f (n+1)-f n| ≤ B*(l+1+n)^d*(2*M*attenuation ν n)) :
    |U| ≤ holeFactor ν d * B * l^d * M := by
  have hh := momentTime_nn hv zero_le_one d
  have hp := zero_le_one.trans hl
  refine (infinite_steps (B := 2*momentTime ν 1 d*B*l^d*M) (half_pos hv)
    (by positivity) hz hf (fun n => (he n).trans ?_)).trans_eq ?_
  · linarith only [mul_le_mul_of_nonneg_left
      (momentTime_bound hv zero_le_one hl (Nat.cast_nonneg n) hd)
      (by positivity : 0 ≤ 2*B*M)]
  · unfold holeFactor
    ring

end FCI.Box
