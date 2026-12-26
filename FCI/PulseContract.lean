module

public import FCI.PulseSquare
public import FCI.Evolution
public import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Schwarz inequality and operator-norm contractivity

No factor depending on the Hilbert-space dimension is involved.
-/

@[expose] public section
noncomputable section
namespace FCI.Cooling.Pulse
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {t : ℝ} (p : Pulse E)

theorem schwarz (ht : 0 ≤ t) (A : Obs E) (v : E) :
    ‖p.run t A v‖^2 ≤ val (p.run t (star A*A)) v := by
  let B (s : ℝ) := p.run s A
  let Y (s : ℝ) := star (B s)*B s
  let D (s : ℝ) := star (p.gen (B s))*B s + star (B s)*p.gen (B s)
  let f (s : ℝ) := val (p.run (t-s) (Y s)) v
  let g (s : ℝ) := val (p.run (t-s) (D s - p.gen (Y s))) v
  have hd (s : ℝ) : HasDerivAt f (g s) s := by
    have he : HasDerivAt Y (D s) s := (p.time' A s).star.mul (p.time' A s)
    exact val_deriv (duhamel _ _ he) v
  have hz (s : ℝ) (hs : s ≤ t) : g s ≤ 0 := by
    have hh (w : E) : 0 ≤ val (p.gen (Y s) - D s) w := by
      unfold Y D
      rw [square_identity]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (p.pos i) (sq_nonneg _)
    have hi := p.positive (sub_nonneg.mpr hs) hh v
    rw [map_sub,val_sub,sub_nonneg] at hi
    unfold g
    rw [map_sub,val_sub,sub_nonpos]
    exact hi
  have hm : AntitoneOn f (Set.Icc 0 t) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun s _ => (hd s).continuousAt.continuousWithinAt)
      (fun s _ => (hd s).hasDerivWithinAt) (fun s hs => hz s (interior_subset hs).2)
  have hi := hm (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
  simpa only [f,Y,B,sub_self,sub_zero,initial,one_apply_eq_self,square_val] using hi

theorem contractive : Contractive p.gen := by
  intro t ht A
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  have hv (w : E) : val (star A*A) w ≤ val (((‖A‖^2:ℝ):ℂ) • (1:Obs E)) w := by
    rw [square_val,val_smul,val_one,← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm w) _
  have he := (p.schwarz ht A v).trans (p.mono ht hv v)
  rw [map_smul,unital,val_smul,val_one,← mul_pow] at he
  exact le_of_sq_le_sq he (by positivity)

end FCI.Cooling.Pulse
