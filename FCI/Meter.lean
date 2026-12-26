module

public import FCI.ChangeRate

/-!
# Extensive finite-net energy and the two error budgets
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.Box
open Fock

variable {L H N n : ℕ} {P : Envelope} {U : Finset ℂ} {b : Scan} {t : Twist}

def meter (U : Finset ℂ) (t : Twist) (v : Space L H) :=
  residual t v + sense U .two t v

theorem signed_reg (N : ℕ) : Regular (signed (L := L) (H := H) N) := by
  have he : signed (L := L) (H := H) N =
      (N:ℝ) • (fun v : Space L H => ‖v‖^2) - countIn univ := funext (signed_eq _)
  rw [he]
  exact (Regular.norm.smul _).sub (Regular.sum _ fun _ _ => Regular.op _)

theorem sense_reg (U : Finset ℂ) (d : Scan) (t : Twist) :
    Regular (sense (L := L) (H := H) U d t) := by
  rw [show sense (L := L) (H := H) U d t =
    (fun v => ∑ c ∈ U, qfield (button d t c) v) from funext (field_sense d U t)]
  exact Regular.sum _ fun _ _ => qfield_reg _

variable [NeZero L] [NeZero H]

theorem residual_fields (t : Twist) :
    residual (L := L) (H := H) t = qfield (button .two t 0) +
      qfield (leakWord t 0) + qfield (leakWord t 1) := by
  funext v
  rw [← site_sum]
  simp only [Pi.add_apply,qfield,button_sample,siteError,sum_add_distrib]
  rfl

theorem residual_reg (t : Twist) : Regular (residual (L := L) (H := H) t) := by
  rw [residual_fields]
  exact ((qfield_reg _).add (qfield_reg _)).add (qfield_reg _)

theorem meter_reg (U : Finset ℂ) (t : Twist) : Regular (meter (L := L) (H := H) U t) :=
  (residual_reg t).add (sense_reg U .two t)

theorem meter_nn (U : Finset ℂ) (t : Twist) (v : Space L H) : 0 ≤ meter U t v :=
  add_nonneg (residual_nn ..) (sense_nn ..)

omit [NeZero L] [NeZero H] in
theorem stage_two (U : Finset ℂ) (t : Twist) :
    stageCost (L := L) (H := H) U .two t = residual t + sense U .three t := rfl

omit [NeZero L] [NeZero H] in
theorem stage_three (U : Finset ℂ) (t : Twist) :
    stageCost (L := L) (H := H) U .three t = residual t := by
  ext; simp [stageCost]

theorem stage_reg (U : Finset ℂ) (b : Scan) (t : Twist) :
    Regular (stageCost (L := L) (H := H) U b t) := by
  cases b
  · exact (residual_reg t).add (sense_reg U .three t)
  · rw [stage_three]
    exact residual_reg t

theorem Calibrated.paid (h : Calibrated P U) (b : Scan) (t : Twist) (v : Space L H) :
    sense U b t v ≤ P.M^2 * meter U t v := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (residual_nn t v))
    (sq_nonneg P.M) : P.M^2 * sense U .two t v ≤ _)
  cases b
  · exact le_mul_of_one_le_left (sense_nn ..) (one_le_pow₀ P.Mge)
  · exact h.three_le t v

namespace Firing

variable (a : Firing P U b t N L H)

theorem sense_le (hn : Large U n) (d : Scan) (v : Space L H) :
    a.drive n (sense U d t) v ≤ P.rateCost U * (n:ℝ)⁻¹ *
      (sense U d t v + U.card * sense U b t v) := by
  have he : sense (L := L) (H := H) U d t =
      (fun v => ∑ c ∈ U, qfield (button d t c) v) := funext (field_sense d U t)
  rw [he,eval_sum]
  have hh := sum_le_sum (s := U) fun c hc =>
    a.field_le hn v (a.cal.buttons d t (mem_insert_of_mem hc)) (fun _ hg x => button_zero hg d _ x)
  rwa [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at hh

theorem residual_le (hn : Large U n) (v : Space L H) :
    a.drive n (residual t) v ≤ P.rateCost U * (n:ℝ)⁻¹ *
      (residual t v + 3 * sense U b t v) := by
  have ha := a.field_le hn v (a.cal.buttons .two t (mem_insert_self 0 U))
    (fun _ hg x => button_zero hg .two _ x)
  have hb i := a.field_le hn v (a.cal.leaks t i) (fun _ hg x => leak_zero hg x i)
  rw [residual_fields,map_add,map_add]
  simp only [Pi.add_apply]
  linarith only [ha,hb 0,hb 1]

end Firing

def Envelope.energyCost (P : Envelope) (U : Finset ℂ) :=
  P.rateCost U * (1 + (4 + U.card) * P.M^2)

theorem Envelope.energy_nn (P : Envelope) (U : Finset ℂ) : 0 ≤ P.energyCost U :=
  mul_nonneg (P.rate_nn _) (by positivity)

namespace Firing

variable (a : Firing P U b t N L H)

theorem combined (hn : Large U n) (v : Space L H)
    {F : Space L H → ℝ} (hf : a.drive n F v ≤ P.rateCost U * (n:ℝ)⁻¹ *
      (P.M^2 * meter U t v + U.card * sense U b t v)) :
    a.drive n (residual t + F) v ≤ P.energyCost U * (n:ℝ)⁻¹ * meter U t v := by
  rw [map_add,Pi.add_apply,Envelope.energyCost]
  have ht := a.cal.paid b t v
  have he : residual t v ≤ meter U t v := le_add_of_nonneg_right (sense_nn ..)
  have hp := P.rate_nn U
  have hx : 0 ≤ P.rateCost U * (n:ℝ)⁻¹ := by positivity
  linarith only [a.residual_le hn v,hf,mul_le_mul_of_nonneg_left he hx,
    mul_le_mul_of_nonneg_left ht (mul_nonneg hx (show 0 ≤ 3+(U.card:ℝ) by positivity))]

theorem both (hn : Large U n) (v : Space L H) (d : Scan) :
    a.drive n (residual t + sense U d t) v ≤
      P.energyCost U * (n:ℝ)⁻¹ * meter U t v := by
  exact a.combined hn v ((a.sense_le hn d v).trans
    (mul_le_mul_of_nonneg_left (add_le_add_left (a.cal.paid d t v) _)
      (mul_nonneg (P.rate_nn _) (by positivity))))

theorem meter_le (hn : Large U n) (v : Space L H) :
    a.drive n (meter U t) v ≤ P.energyCost U * (n:ℝ)⁻¹ * meter U t v :=
  a.both hn v .two

theorem stage_le (hn : Large U n) (v : Space L H) :
    a.drive n (stageCost U b t) v ≤ P.energyCost U * (n:ℝ)⁻¹ * meter U t v := by
  cases b
  · exact a.both hn v .three
  · rw [stage_three,← add_zero (residual t)]
    apply a.combined hn v
    rw [map_zero,Pi.zero_apply]
    have hp := P.rate_nn U
    have hx := meter_nn U t v
    have hy := sense_nn .three t v U
    positivity

end Firing

end FCI.Box
