module

public import FCI.Bose.Pour.Attached
public import FCI.Bose.Pour.Energy
public import FCI.Score

/-!
# The normalized charge score has a rate bound independent of the chosen radius
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Pour
open Fock Box Grid
open _root_.FCI.Frame (Site Z)
variable {L H N n j : ℕ} {U : Finset ℂ} {P : Envelope} {t : Twist} {c : ℂ}
variable [NeZero L] [NeZero H]

def scoreLimit (P : Envelope) (U : Finset ℂ) := 25602 * U.card * rates P U

theorem scoreLimit_nn (P : Envelope) (U : Finset ℂ) : 0 ≤ scoreLimit P U :=
  mul_nonneg (by positivity) (rates_nn P U)

theorem score_reg (hf : Fits n L H) (U : Finset ℂ) (t : Twist) :
    Form (score (L := L) (H := H) U n t) :=
  ((reward_reg hf U t).smul ((Grid.radius n)^2)⁻¹).sub ((sense_form U t).smul share)

namespace RefillData

variable (a : RefillData P U t N L H)

theorem earning_abs (hn : Enough U n) (hf : Fits n L H)
    (hc : c ∈ U) (hj : j ∈ shells n) (v : Space L H) :
    |a.drive n (earning c j t) v| ≤
      256 * (Grid.radius n)^2 * rates P U * sense U t v := by
  let B := 2 * rates P U * sense U t v
  have hp := rates_nn P U
  have hx := sense_nn t v U
  have hb : 0 ≤ B := by unfold B; positivity
  have hi (z) : |a.drive n (fun w => ∑ i : Fin 2, pool (attached t c z i) w) v| ≤ 2 * B := by
    simpa only [card_univ,Fintype.card_fin,Nat.cast_ofNat] using
      eval_card univ (a.drive n) (fun i => pool (attached t c z i)) v
        (fun i _ => a.attached_abs hn hc z i v)
  have he := eval_card (disk 0 (Grid.D*j)) (a.drive n)
    (fun z w => ∑ i : Fin 2, pool (attached t c z i) w) v (fun z _ => hi z)
  have hs := (Nat.cast_le.mpr (card_le_card (Grid.mono 0 (subradius hj)))).trans (hn.base.area (mem_singleton_self 0))
  rw [earning_fields hf hj,map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  apply (add_le_add (mul_le_mul (hn.bounty_bound hj)
    (a.sensor_abs hn hc v) (abs_nonneg _) (by positivity))
      (he.trans (mul_le_mul_of_nonneg_right hs (by positivity)))).trans
  exact le_of_eq (by unfold B; ring)

theorem credit_abs (hn : Enough U n) (hf : Fits n L H)
    (hc : c ∈ U) (v : Space L H) :
    |a.drive n (credit c n t) v| ≤
      25600 * (Grid.radius n)^2 * rates P U * sense U t v := by
  unfold credit
  rw [eval_sum (shells n) _ (fun j w => Grid.factor j * earning c j t w)]
  apply (abs_sum_le_sum_abs ..).trans
  have he := sum_le_sum (s := shells n) fun j hj =>
    mul_le_mul_of_nonneg_left (a.earning_abs hn hf hc hj v) (factor_pos j).le
  simp only [eval_smul,abs_mul,abs_of_pos (factor_pos _)]
  rw [← sum_mul] at he
  have hp := rates_nn P U
  have hx := sense_nn t v U
  apply (he.trans (mul_le_mul_of_nonneg_right (factors hn.base.pos) (by positivity))).trans
  exact le_of_eq (by ring)

theorem score_change (hn : Enough U n) (hf : Fits n L H) (v : Space L H) :
    |a.drive n (score U n t) v| ≤ scoreLimit P U * sense U t v := by
  have hr := radius_pos hn.base.pos
  have hp := rates_nn P U
  have hx := sense_nn t v U
  have he : |a.drive n (reward U n t) v| ≤
      U.card * (25600 * (Grid.radius n)^2 * rates P U * sense U t v) :=
    eval_card U _ (fun c => credit c n t) _ (fun _ hc => a.credit_abs hn hf hc v)
  have hd : |a.drive n (sense U t) v| ≤ U.card * (2 * rates P U * sense U t v) := by
    rw [show sense (L := L) (H := H) U t =
      (fun w => ∑ c ∈ U, pool (sensor t c) w) from funext (field_sense U t)]
    simpa only [← field_sense] using
      eval_card U (a.drive n) (fun c => pool (sensor t c)) v (fun _ hc => a.sensor_abs hn hc v)
  change |a.drive n (((Grid.radius n)^2)⁻¹ • reward U n t - share • sense U t) v| ≤ _
  rw [map_sub,map_smul,map_smul,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos (show 0 < ((Grid.radius n)^2)⁻¹ by positivity),abs_of_pos share_pos]
  apply (add_le_add (mul_le_mul_of_nonneg_left he (by positivity))
    ((mul_le_of_le_one_left (abs_nonneg _) (by norm_num [share] : share ≤ 1)).trans hd)).trans
  exact le_of_eq (by unfold scoreLimit; field_simp; ring)

end RefillData

end FCI.Bose.Pour
