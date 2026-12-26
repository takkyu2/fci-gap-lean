module

public import FCI.ResolveLocal
public import FCI.TimeTrade

/-!
# A single light cone for all times in the iterated mean
-/

@[expose] public section
noncomputable section
open Real Finset Module MeasureTheory Filter Topology
namespace FCI.Radius
open Cooling Box Screen Fock Flow Flow.Resolution

variable {L H : ℕ} [NeZero L] [NeZero H] {r V M N R D δ ν κ a b m ρ : ℝ}
    {x y : Cell L H} {A B K : EndC L H} {T : Submodule ℂ (Space L H)}


omit [NeZero L] [NeZero H]
variable {d : Scale L H r V}

theorem timeMean_error {S : Submodule ℂ (EndC L H)} {t : ℝ} (ht : 0 < t)
    (h : ∀ s : ℝ, |s| ≤ t → error S (orbit K A s) ≤ M) :
    error S (timeMean K A t) ≤ M := by
  have he := primitive_error (S := S) (K := K) (A := A) (t := t) (C := M)
    (by rwa [abs_of_pos ht])
  rw [abs_of_pos ht] at he
  rw [timeMean,← Complex.coe_smul,error_quotient,map_smul,norm_smul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht),← error_quotient]
  exact (mul_le_mul_of_nonneg_left he (inv_pos.mpr ht).le).trans_eq (by field_simp)

theorem Distributed.smoothen_error (h : Distributed d M K) (hm : 0 ≤ M)
    (hk : star K = K) (hd : 0 < δ) (ha : Series d x N A) (n : ℕ) (R : ℝ) :
    error (Supported.space (sites (d.region x R)) 0) (smoothen K δ A n) ≤
      N * V * exp ((speed V M+1)*(n*duration δ) - (r/2)*R) := by
  let S := Supported.space (sites (d.region x R)) 0
  have hs (k : ℕ) (t : ℝ) :
      error S (orbit K (smoothen K δ A k) t) ≤
        N*V*exp ((speed V M+1)*(|t| + k*duration δ) - (r/2)*R) := by
    induction k generalizing t with
    | zero =>
      rw [smoothen,Nat.cast_zero,zero_mul,add_zero]
      exact h.orbit_error hm hk ha t R
    | succ k ih =>
      rw [smoothen,orbit_mean]
      apply timeMean_error (duration_pos hd)
      intro u hu
      rw [← orbit_add]
      refine (ih (u+t)).trans ?_
      refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr (sub_le_sub ?_ le_rfl)) (mul_nonneg ha.nn d.size)
      apply mul_le_mul_of_nonneg_left _ (velocity_pos V hm).le
      rw [Nat.cast_succ,add_mul,one_mul]
      linarith only [abs_add_le u t,hu]
  simpa only [orbit_zero,abs_zero,zero_add] using hs n 0

end FCI.Radius
