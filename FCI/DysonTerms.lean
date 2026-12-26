module

public import FCI.Evolution
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Time-dependent linear evolution with a continuous bounded generator
-/

@[expose] public section
noncomputable section
open MeasureTheory Real
namespace FCI.Flow
open Cooling

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {G : ℝ → Obs X} {C : ℝ}

def iterate (G : ℝ → Obs X) (v : X) : ℕ → ℝ → X
  | 0 => fun _ => v
  | n+1 => fun t => ∫ s in (0:ℝ)..t, G s (iterate G v n s)

def velocity (G : ℝ → Obs X) (v : X) : ℕ → ℝ → X
  | 0 => fun _ => 0
  | n+1 => fun t => G t (iterate G v n t)

theorem iterate_deriv (hg : Continuous G) (v : X) (n : ℕ) (t : ℝ) :
    HasDerivAt (iterate G v n) (velocity G v n t) t := by
  induction n generalizing t with
  | zero => exact hasDerivAt_const _ _
  | succ n ih =>
    have hc : Continuous (fun s => G s (iterate G v n s)) :=
      hg.clm_apply (continuous_iff_continuousAt.mpr fun s => (ih s).continuousAt)
    exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

omit [CompleteSpace X] in
theorem iterate_succ_zero (G : ℝ → Obs X) (v : X) (n : ℕ) :
    iterate G v (n+1) 0 = 0 := by simp [iterate]

omit [CompleteSpace X] in
private theorem integrate_exp {f g : ℝ → X} {B T : ℝ}
    (hd : ∀ t, HasDerivAt f (g t) t) (h0 : f 0 = 0) (hb : 0 ≤ B) (ht : 0 ≤ T)
    (he : ∀ t ≥ (0:ℝ), ‖g t‖ ≤ C*B*exp (C*t)) :
    ‖f T‖ ≤ B*exp (C*T) := by
  have hh (t : ℝ) : HasDerivAt (fun s => B*exp (C*s)) (C*B*exp (C*t)) t := by
    convert ((hasDerivAt_exp (C*t)).comp t ((hasDerivAt_id' t).const_mul C)).const_mul B using 1
    · rfl
    ring
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => (hd t).hasDerivWithinAt)
    ?_ hh (fun t h => he t h.1) (Set.right_mem_Icc.mpr ht)
  rw [h0,norm_zero]
  positivity

theorem iterate_norm (hg : Continuous G) (hc : 0 ≤ C) (hk : ∀ s, ‖G s‖ ≤ C)
    (v : X) (n : ℕ) (t : ℝ) :
    ‖iterate G v n t‖ ≤ (1/2)^n*‖v‖*exp (2*C*|t|) := by
  induction n generalizing t with
  | zero =>
    rw [iterate,pow_zero,one_mul]
    exact le_mul_of_one_le_right (norm_nonneg _) (one_le_exp_iff.mpr (by positivity))
  | succ n ih =>
    have he (s) : ‖velocity G v (n+1) s‖ ≤ 2*C*((1/2)^(n+1)*‖v‖)*exp (2*C*|s|) := by
      refine ((G s).le_opNorm (iterate G v n s)).trans ?_
      refine (mul_le_mul (hk _) (ih s) (norm_nonneg _) hc).trans_eq ?_
      rw [pow_succ]
      ring
    have hd := iterate_deriv hg v (n+1)
    rcases le_total 0 t with ht|ht
    · rw [abs_of_nonneg ht]
      exact integrate_exp hd (iterate_succ_zero ..) (by positivity) ht
        fun s hs => by simpa only [abs_of_nonneg hs] using he s
    rw [abs_of_nonpos ht]
    have hh (s) : HasDerivAt (fun u => iterate G v (n+1) (-u)) (-velocity G v (n+1) (-s)) s := by
      simpa only [neg_smul,one_smul,Function.comp_def] using! (hd (-s)).scomp s (hasDerivAt_id' s).neg
    have hu := integrate_exp (B := (1/2)^(n+1)*‖v‖) (C := 2*C) hh (by simp [iterate_succ_zero])
      (by positivity) (neg_nonneg.mpr ht) fun s hs => by
        simpa only [norm_neg,abs_neg,abs_of_nonneg hs] using he (-s)
    simpa only [neg_neg] using hu

end FCI.Flow
