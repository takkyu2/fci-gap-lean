module

public import FCI.PairedRead
public import FCI.Tilt

/-!
# A uniform variation bound for the earned charge itself
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.Box
open Fock Grid

variable {L H N n j : ℕ} {U : Finset ℂ} {P : Envelope} {b : Scan} {c : ℂ} {t : Twist}

theorem eval_card {I : Type} (s : Finset I) (G : Action L H)
    (f : I → Space L H → ℝ) (v : Space L H) {B : ℝ}
    (h : ∀ i ∈ s, |G (f i) v| ≤ B) :
    |G (fun w => ∑ i ∈ s, f i w) v| ≤ s.card * B := by
  rw [eval_sum]
  exact (abs_sum_le_sum_abs ..).trans (by simpa only [nsmul_eq_mul] using sum_le_card_nsmul s _ _ h)

def reserve : ℝ := 1/1200

theorem reserve_pos : 0 < reserve := by norm_num [reserve]

def score [NeZero L] [NeZero H] (U : Finset ℂ) (b : Scan) (n : ℕ) (t : Twist) (v : Space L H) :=
  ((radius n)^2)⁻¹ * reward U b n t v - reserve * sense U b t v

def Envelope.scoreCost (P : Envelope) (U : Finset ℂ) := 23602 * U.card * P.rateCost U

theorem Envelope.score_nn (P : Envelope) (U : Finset ℂ) : 0 ≤ P.scoreCost U :=
  mul_nonneg (by positivity) (P.rate_nn U)

variable [NeZero L] [NeZero H]

theorem score_reg (hf : Fits n L H) (U : Finset ℂ) (b : Scan) (t : Twist) :
    Regular (score (L := L) (H := H) U b n t) :=
  ((reward_reg hf U b t).smul ((radius n)^2)⁻¹).sub ((sense_reg U b t).smul reserve)

namespace Firing

variable (a : Firing P U b t N L H)

theorem yield_abs (hn : Large U n) (hf : Fits n L H)
    (hc : c ∈ U) (hj : j ∈ shells n) (v : Space L H) :
    |a.drive n (yieldAt b c j t) v| ≤
      236 * (radius n)^2 * P.rateCost U * sense U b t v := by
  let B := 2 * P.rateCost U * sense U b t v
  have hp := P.rate_nn U
  have hx := sense_nn b t v U
  have hb : 0 ≤ B := by unfold B; positivity
  have hi (z) : |a.drive n (fun w => ∑ i : Fin 2, qfield (attached b t c z i) w) v| ≤ 2 * B := by
    simpa only [card_univ,Fintype.card_fin,Nat.cast_ofNat] using
      eval_card univ (a.drive n) (fun i => qfield (attached b t c z i)) v
        (fun i _ => a.attached_abs hn hc z i v)
  have he := eval_card (disk c (D*j)) (a.drive n)
    (fun z w => ∑ i : Fin 2, qfield (attached b t c z i) w) v (fun z _ => hi z)
  have hs := (Nat.cast_le.mpr (card_le_card (Grid.mono c (subradius hj)))).trans (hn.area hc)
  rw [yield_fields hf hj,map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  apply (add_le_add (mul_le_mul (hn.bonus_bound hc hj b)
    (a.sensor_abs hn hc v) (abs_nonneg _) (by positivity))
      (he.trans (mul_le_mul_of_nonneg_right hs (by positivity)))).trans
  exact le_of_eq (by unfold B; ring)

theorem payment_abs (hn : Large U n) (hf : Fits n L H)
    (hc : c ∈ U) (v : Space L H) :
    |a.drive n (payment b c n t) v| ≤
      23600 * (radius n)^2 * P.rateCost U * sense U b t v := by
  unfold payment
  rw [eval_sum (shells n) _ (fun j w => Grid.factor j * yieldAt b c j t w)]
  apply (abs_sum_le_sum_abs ..).trans
  have he := sum_le_sum (s := shells n) fun j hj =>
    mul_le_mul_of_nonneg_left (a.yield_abs hn hf hc hj v) (factor_pos j).le
  simp only [eval_smul,abs_mul,abs_of_pos (factor_pos _)]
  rw [← sum_mul] at he
  have hp := P.rate_nn U
  have hx := sense_nn b t v U
  apply (he.trans (mul_le_mul_of_nonneg_right (factors hn.pos) (by positivity))).trans
  exact le_of_eq (by ring)

theorem score_change (hn : Large U n) (hf : Fits n L H) (v : Space L H) :
    |a.drive n (score U b n t) v| ≤ P.scoreCost U * sense U b t v := by
  have hr := radius_pos hn.pos
  have hp := P.rate_nn U
  have hx := sense_nn b t v U
  have he : |a.drive n (reward U b n t) v| ≤
      U.card * (23600 * (radius n)^2 * P.rateCost U * sense U b t v) :=
    eval_card U _ (fun c => payment b c n t) _ (fun _ hc => a.payment_abs hn hf hc v)
  have hd : |a.drive n (sense U b t) v| ≤ U.card * (2 * P.rateCost U * sense U b t v) := by
    rw [show sense (L := L) (H := H) U b t =
      (fun w => ∑ c ∈ U, qfield (button b t c) w) from funext (field_sense b U t)]
    simpa only [← field_sense] using
      eval_card U (a.drive n) (fun c => qfield (button b t c)) v (fun _ hc => a.sensor_abs hn hc v)
  change |a.drive n (((radius n)^2)⁻¹ • reward U b n t - reserve • sense U b t) v| ≤ _
  rw [map_sub,map_smul,map_smul,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos (show 0 < ((radius n)^2)⁻¹ by positivity),abs_of_pos reserve_pos]
  apply (add_le_add (mul_le_mul_of_nonneg_left he (by positivity))
    ((mul_le_of_le_one_left (abs_nonneg _) (by norm_num [reserve] : reserve ≤ 1)).trans hd)).trans
  exact le_of_eq (by unfold Envelope.scoreCost; field_simp; ring)

end Firing

end FCI.Box
