module

public import FCI.MeshProof

/-!
# Norm control from all one-particle removals

The coefficient of the preceding error is one, with no ratio of the
number of orbitals to the number of particles at each induction step.
-/

@[expose] public section
noncomputable section
open Finset
open scoped InnerProductSpace
namespace FCI.Fock
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} {v w : State ι}

theorem ann_lift (A : Matrix ι ι ℂ) (i : ι) (v : State ι) :
    ann i (dΓ A v) = dΓ A (ann i v) + mode (A i) v := by
  rw [dΓ_rows,dΓ_rows,map_sum]
  have he (j : ι) :
      ann i (create j (mode (A j) v)) =
      create j (mode (A j) (ann i v)) + if i = j then mode (A j) v else 0 := by
    have h := ann_create i j (mode (A j) v)
    rw [ann_mode,map_neg,← sub_eq_add_neg,sub_eq_iff_eq_add'] at h
    exact h
  simp only [he,sum_add_distrib]
  simp

theorem Sector.lift (hv : Sector n v) (A : Matrix ι ι ℂ) : Sector n (dΓ A v) := by
  rw [dΓ_rows]
  cases n with
  | zero => simpa only [hv.empty,map_zero,sum_const_zero] using
      (show Sector 0 (0 : State ι) from fun s hs => (hs rfl).elim)
  | succ n => exact Sector.sum fun i => (hv.mode _).raise _

theorem Sector.mass (hv : Sector n v) : ∑ i, ‖ann i v‖^2 = (n:ℝ)*‖v‖^2 := by
  rw [← countIn,count_energy,energy,hv.charge_eq,inner_smul_right,inner_self_eq_norm_sq_to_K]
  simp [← Complex.ofReal_pow]

theorem Sector.reassemble {a b : ℝ} (hv : Sector (n+1) v) (hw : Sector (n+1) w)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ i, ‖ann i w‖ ≤ a*‖ann i v‖ + b*‖v‖) :
    ‖w‖ ≤ (a+Fintype.card ι*b)*‖v‖ := by
  have he (i) : ‖ann i w‖^2 ≤ a^2*‖ann i v‖^2+(2*a*b+b^2)*‖v‖^2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (h i) 2).trans ?_
    linarith only [mul_le_mul_of_nonneg_left (ann_contract i v)
      (by positivity : 0 ≤ 2*a*b*‖v‖)]
  have ht := sum_le_sum (s := univ) (fun i _ => he i)
  rw [sum_add_distrib,← mul_sum,hv.mass,hw.mass,sum_const,card_univ,nsmul_eq_mul] at ht
  have hc : (Fintype.card ι:ℝ) ≤ (Fintype.card ι:ℝ)^2 := by
    exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) (Fintype.card ι)
  have hn : 1 ≤ ((n+1:ℕ):ℝ) := by simp
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < ↑(n+1:ℕ) by positivity)
  linarith only [ht,mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ b^2*‖v‖^2),
    mul_le_mul_of_nonneg_right hn (by positivity :
      0 ≤ (2*a*(Fintype.card ι:ℝ)*b+(Fintype.card ι:ℝ)^2*b^2)*‖v‖^2)]

end FCI.Fock
