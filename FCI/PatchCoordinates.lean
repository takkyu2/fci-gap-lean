module

public import FCI.PatchComparison
public import FCI.MotionTranslate

/-!
# Translation covariance for the full scheduled evolution
-/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open Fock _root_.FCI.Frame Jets Harmonic

variable {L H : ℕ}

namespace Motion

open Matrix
variable [NeZero L] [NeZero H] (θ : Twist) (u v z : ℂ)

open Flow Cooling Screen MetricPath
open Radius (Series)

namespace Schedule
variable (f : Schedule L H) (P : Params) {c x : Cell L H} {A : EndC L H}
variable {l d b m C B M K : ℝ}

variable (a : Cell L H)

theorem shift_drive : translate θ a (f.drive θ P) = (f.shift a).drive θ P :=
  covariance (represents θ a)

theorem shift_move : translate θ a (f.move θ P) = (f.shift a).move θ P := by
  let K := (f.shift a).drive θ P
  let Y := fun s : ℝ => translate θ a (evolve (f.drive θ P) s)
  have hd (s : ℝ) : HasDerivAt Y (K * Y s) s := by
    have hh : HasDerivAt (evolve (f.drive θ P))
        (f.drive θ P * evolve (f.drive θ P) s) s :=
      hasDerivAt_exp_smul_const' (f.drive θ P) s
    rw [show K * Y s = translate θ a (f.drive θ P * evolve (f.drive θ P) s) by
      rw [translate_mul,shift_drive]]
    exact ((translate θ a).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt _ hh
  apply ContinuousLinearMap.ext
  intro w
  have ht (s : ℝ) : HasDerivAt (fun t => evolve K (1-t) (Y t w)) 0 s := by
    simpa only [mul_apply_eq_comp,sub_self,map_zero] using! duhamel K 1 (clm_at (hd s) w)
  have h₁ := is_const_of_deriv_eq_zero (fun s => (ht s).differentiableAt)
    (fun s => (ht s).deriv) 1 0
  simp only [sub_self,sub_zero,evolve_zero,one_apply_eq_self,Y,translate_one] at h₁
  exact h₁

end Schedule

end Motion
end FCI.Box
