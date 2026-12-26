module

public import FCI.Bose.Pour.Aggregate

/-!
# Surface-to-volume error for the detector energy and upper-band energy
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Pour
open Fock Box Grid
open _root_.FCI.Frame (Site Z)
variable {L H N n j : ℕ} {U : Finset ℂ} {P : Envelope} {t : Twist} {c : ℂ}

open Canonical (spinHigh)

theorem sense_form (U : Finset ℂ) (t : Twist) :
    Form (sense (L := L) (H := H) U t) := by
  rw [show sense (L := L) (H := H) U t =
    (fun v => ∑ c ∈ U, pool (sensor t c) v) from funext (field_sense U t)]
  exact Form.sum _ fun _ _ => pool_reg _

variable [NeZero L] [NeZero H]

theorem high_pool (t : Twist) :
    spinHigh (L := L) (H := H) t = pool (upperRow t 0) + pool (upperRow t 1) := by
  funext v
  rw [high_rows,Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two,sum_add_distrib,Pi.add_apply,pool]
  rfl

theorem high_form (t : Twist) : Form (spinHigh (L := L) (H := H) t) := by
  rw [high_pool]
  exact (pool_reg _).add (pool_reg _)

theorem test_form (U : Finset ℂ) (t : Twist) : Form (test (L := L) (H := H) U t) :=
  (sense_form U t).add (high_form t)

def budget (P : Envelope) (U : Finset ℂ) := rates P U * (U.card+3)

theorem budget_nn (P : Envelope) (U : Finset ℂ) : 0 ≤ budget P U :=
  mul_nonneg (rates_nn ..) (by positivity)

namespace RefillData
variable (a : RefillData P U t N L H)

theorem sense_le (hn : Enough U n) (v : Space L H) :
    a.drive n (sense U t) v ≤ rates P U * (n:ℝ)⁻¹ *
      (sense U t v + U.card * sense U t v) := by
  have he : sense (L := L) (H := H) U t =
      (fun v => ∑ c ∈ U, pool (sensor t c) v) := funext (field_sense U t)
  rw [he,eval_sum]
  have hh := sum_le_sum (s := U) fun c hc =>
    a.field_le hn v (a.cal.sensors t hc) (fun _ hg x => sensor_zero hg _ x)
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,← field_sense] at hh
  exact hh

theorem upper_le (hn : Enough U n) (v : Space L H) :
    a.drive n (spinHigh t) v ≤ rates P U * (n:ℝ)⁻¹ *
      (spinHigh t v + 2 * sense U t v) := by
  have hh (i) := a.field_le hn v (a.cal.upper t i) (fun _ hg x => upper_zero hg x i)
  rw [high_pool,map_add,Pi.add_apply,Pi.add_apply]
  linarith only [hh 0,hh 1]

theorem energy_le (hn : Enough U n) (v : Space L H) :
    a.drive n (test U t) v ≤ budget P U * (n:ℝ)⁻¹ * test U t v ∧
    a.drive n (spinHigh t) v ≤ budget P U * (n:ℝ)⁻¹ * test U t v := by
  have ht : 0 ≤ rates P U * (n:ℝ)⁻¹ := mul_nonneg (rates_nn ..) (by positivity)
  have hh := mul_nonneg ht (high_nn t v)
  have hs := mul_nonneg ht (sense_nn t v U)
  change a.drive n (sense U t + spinHigh t) v ≤ _ ∧ _
  rw [map_add,Pi.add_apply]
  unfold test budget
  constructor <;> linarith only [a.sense_le hn v,a.upper_le hn v,hh,hs,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) U.card) hh,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) U.card) hs]

end RefillData

end FCI.Bose.Pour
