module

public import FCI.PulseTime
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Duhamel comparison for a contraction semigroup

The derivative norm is compared directly to the derivative of the proposed
envelope. This works for both dissipative and Hamiltonian evolution.
-/

@[expose] public section
noncomputable section
open ContinuousLinearMap NormedSpace
namespace FCI.Cooling

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] {f : ℝ → X} {x : X} {s t : ℝ}

theorem apply_deriv {A : ℝ → X →L[ℂ] Y} {D : X →L[ℂ] Y}
    (ha : HasDerivAt A D s) (hf : HasDerivAt f x s) :
    HasDerivAt (fun r => A r (f r)) (D (f s) + A s x) s :=
  (((restrictScalarsL ℂ X Y ℝ ℝ).hasFDerivAt.comp_hasDerivAt _ ha).clm_apply hf)

variable [CompleteSpace X] {G : Obs X}

theorem backwards (G : Obs X) (s t : ℝ) :
    HasDerivAt (fun r => evolve G (t-r)) (-(evolve G (t-s)*G)) s := by
  simpa only [Function.comp_def,neg_smul,one_smul,evolve] using!
    (hasDerivAt_exp_smul_const G (t-s)).scomp s ((hasDerivAt_id' s).const_sub t)

theorem duhamel (G : Obs X) (t : ℝ) (hf : HasDerivAt f x s) :
    HasDerivAt (fun r => evolve G (t-r) (f r)) (evolve G (t-s) (x-G (f s))) s := by
  simpa only [neg_apply,mul_apply_eq_comp,map_add,map_neg,sub_eq_neg_add] using
    apply_deriv (backwards G s t) hf

def Contractive (G : Obs X) := ∀ t ≥ (0:ℝ), ∀ x, ‖evolve G t x‖ ≤ ‖x‖

theorem Contractive.bound (hg : Contractive G) (ht : 0 ≤ t) {g : ℝ → X}
    (hf : ∀ s, HasDerivAt f (g s) s) {b d : ℝ → ℝ}
    (hb : ∀ s, HasDerivAt b (d s) s)
    (hi : ‖f 0‖ ≤ b 0)
    (he : ∀ s ∈ Set.Ico 0 t, ‖g s - G (f s)‖ ≤ d s) :
    ‖f t‖ ≤ b t := by
  have hd (s) := duhamel G t (hf s)
  have h0 : ‖evolve G (t-0) (f 0)‖ ≤ b 0 := (hg _ (by simpa using ht) _).trans hi
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun s _ => (hd s).continuousAt.continuousWithinAt)
    (fun s _ => (hd s).hasDerivWithinAt) h0 hb
    (fun s hs => (hg _ (sub_nonneg.mpr hs.2.le) _).trans (he s hs)) (Set.right_mem_Icc.mpr ht)
  simpa only [sub_self,evolve_zero,one_apply_eq_self] using h

end FCI.Cooling
