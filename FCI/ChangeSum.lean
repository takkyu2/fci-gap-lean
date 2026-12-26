module

public import FCI.Incidence

/-!
# Summing the errors of a single detection channel

There are two budgets. General measurements use the whole area and both
signs. A measurement vanishing on the ground space uses only the wall,
and the upper bound suffices.
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.Box
open Fock Grid

namespace Envelope

def shellCost (P : Envelope) := P.outerCost + P.wallCost
def channelCost (P : Envelope) := P.missTotal + P.swapCost * P.shellCost
def rateCost (P : Envelope) (U : Finset ℂ) := P.τ⁻¹ * (U.card * P.channelCost)

theorem shell_nn (P : Envelope) : 0 ≤ P.shellCost := add_nonneg P.outer_nn P.wall_nn
theorem channel_nn (P : Envelope) : 0 ≤ P.channelCost :=
  add_nonneg P.missTotal_nn (mul_nonneg P.swap_nn P.shell_nn)
theorem rate_nn (P : Envelope) (U : Finset ℂ) : 0 ≤ P.rateCost U :=
  mul_nonneg (inv_nonneg.mpr P.τpos.le) (mul_nonneg (Nat.cast_nonneg _) P.channel_nn)

end Envelope

namespace Firing

variable {L H N n : ℕ} [NeZero L] [NeZero H] {P : Envelope} {b : Scan} {U : Finset ℂ}
    {t : Twist} {c : ℂ} {s X : ℝ} (a : Firing P U b t N L H)
    {f : Cell L H → Word L H}

theorem sum_change (hn : 0 < n) (hc : c ∈ U) (v : Space L H)
    (σ : Equiv.Perm (Cell L H)) (hX : 1 ≤ X)
    (w : Cell L H → ℕ → Cell L H → ℝ)
    (hw : ∀ u, ∑ j ∈ shells n, Grid.factor j * ∑ x, w u j x ≤ P.shellCost * X)
    (h : ∀ u j x, s * a.act c j u (qword (f x)) v ≤
        P.missCost * P.reach x (σ x) u * (qword (f x) v + qword (button b t c u) v) +
        P.swapCost * w u j x * qword (button b t c u) v) :
    s * a.mixAct n c (qfield f) v ≤
      P.channelCost * X * (qfield f v + sense U b t v) := by
  let d := button (L := L) (H := H) b t c
  have he := sum_le_sum (s := univ) fun u _ => sum_le_sum (s := shells n) fun j _ =>
    mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) fun x _ => h u j x) (factor_pos j).le
  have he' : s * a.mixAct n c (qfield f) v =
      ∑ u, ∑ j ∈ shells n, Grid.factor j * ∑ x, s * a.act c j u (qword (f x)) v := by
    rw [mix_apply,mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by
      rw [mul_left_comm,← mul_sum]
      exact congrArg (Grid.factor j * ·) (congrArg (s * ·)
        (eval_sum univ (a.act c j u) (fun x => qword (f x)) v))
  rw [he']
  apply he.trans
  simp only [sum_add_distrib,mul_add (Grid.factor _)]
  have ht : ∑ u, ∑ j ∈ shells n, Grid.factor j *
      ∑ x, P.swapCost * w u j x * qword (d u) v ≤
      P.swapCost * (P.shellCost * X) * qfield d v := by
    rw [qfield,mul_sum]
    refine sum_le_sum fun u _ => ?_
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hw u) P.swap_nn)
      (show 0 ≤ qword (d u) v from sq_nonneg _)
    simpa only [mul_sum,sum_mul,mul_left_comm P.swapCost (Grid.factor _),
      mul_assoc (Grid.factor _)] using hh
  apply (add_le_add (P.total_miss σ hn f d v) ht).trans
  have hp := zero_le_one.trans hX
  have hf := qfield_nn f v
  have hd := qfield_nn d v
  have hid : qfield d v ≤ sense U b t v := field_one b hc t v
  rw [Envelope.channelCost,add_mul,add_mul]
  exact add_le_add
    (mul_le_mul (le_mul_of_one_le_right P.missTotal_nn hX) (add_le_add_right hid _)
      (add_nonneg hf hd) (mul_nonneg P.missTotal_nn hp))
    (by
      rw [mul_assoc P.swapCost P.shellCost]
      exact mul_le_mul_of_nonneg_left (hid.trans (le_add_of_nonneg_left hf)) (mul_nonneg P.swap_nn (mul_nonneg P.shell_nn hp)))

theorem total (hn : 0 < n) (v : Space L H) {Y : ℝ}
    (h : ∀ c ∈ U, s * a.mixAct n c (qfield f) v ≤
      P.channelCost * ((radius n)^2*Y) * (qfield f v + sense U b t v)) :
    s * a.drive n (qfield f) v ≤
      P.rateCost U * Y * (qfield f v + sense U b t v) := by
  have hp := P.τpos
  have hr := radius_pos hn
  rw [drive_apply,mul_left_comm,mul_sum]
  have ht := sum_le_card_nsmul U _ _ h
  rw [nsmul_eq_mul] at ht
  apply (mul_le_mul_of_nonneg_left ht (by positivity)).trans
  exact le_of_eq (by rw [Envelope.rateCost]; field_simp)

end Firing
end FCI.Box
