module

public import FCI.DysonTerms

/-!
# Convergence and differentiation of the ordered exponential
-/

@[expose] public section
noncomputable section
open Real
namespace FCI.Flow
open Cooling

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {G : ℝ → Obs X} {C : ℝ}


def path (G : ℝ → Obs X) (v : X) (t : ℝ) := ∑' n, iterate G v n t

theorem path_summable (hg : Continuous G) (hc : 0 ≤ C) (hk : ∀ s, ‖G s‖ ≤ C)
    (v : X) (t : ℝ) : Summable fun n => iterate G v n t :=
  (((summable_geometric_of_lt_one (r := 1/2) (by norm_num) (by norm_num)).mul_right ‖v‖).mul_right
    (exp (2*C*|t|))).of_norm_bounded fun n => iterate_norm hg hc hk v n t

theorem path_zero (hg : Continuous G) (hc : 0 ≤ C) (hk : ∀ s, ‖G s‖ ≤ C)
    (v : X) : path G v 0 = v := by
  rw [path,(path_summable hg hc hk v 0).tsum_eq_zero_add]
  simp [iterate_succ_zero,show iterate G v 0 0 = v from rfl]

theorem path_deriv (hg : Continuous G) (hc : 0 ≤ C) (hk : ∀ s, ‖G s‖ ≤ C)
    (v : X) (t : ℝ) : HasDerivAt (path G v) (G t (path G v t)) t := by
  let R := |t|+1
  have ht : t ∈ Set.Ioo (-R) R := abs_lt.mp (lt_add_one _)
  let u := fun n : ℕ => (1/2)^n*(2*C*‖v‖*exp (2*C*R))
  have hu : Summable u :=
    (summable_geometric_of_lt_one (r := 1/2) (by norm_num) (by norm_num)).mul_right _
  have he (n : ℕ) (s : ℝ) (hs : s ∈ Set.Ioo (-R) R) : ‖velocity G v n s‖ ≤ u n := by
    cases n with
    | zero => rw [velocity,norm_zero]; unfold u; positivity
    | succ n =>
      refine ((G s).le_opNorm _).trans
        ((mul_le_mul (hk _) (iterate_norm hg hc hk v n s) (norm_nonneg _) hc).trans ?_)
      have hl := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (abs_lt.mpr hs).le (show 0 ≤ 2*C by positivity))
      refine (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hl (by positivity)) hc).trans_eq ?_
      unfold u
      rw [pow_succ]; ring
  have hd := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    (g := iterate G v) (g' := velocity G v) (fun n s _ => iterate_deriv hg v n s)
    he ht (path_summable hg hc hk v t) ht
  have hv : Summable fun n => velocity G v n t :=
    hu.of_norm_bounded fun n => he n t ht
  rw [hv.tsum_eq_zero_add,velocity,zero_add] at hd
  unfold path
  rw [(G t).map_tsum (path_summable hg hc hk v t)]
  exact hd

end FCI.Flow
