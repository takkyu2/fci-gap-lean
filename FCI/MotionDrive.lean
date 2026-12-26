module

public import FCI.MotionTorus

/-!
# A position term and a hopping term generate the whole displacement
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

def hop (L H : ℕ) (θ : Twist) (v : ℂ) :=
  between θ θ (fun p : Cell L H => omega (momentum θ p) v)

def force (L H : ℕ) (θ : Twist) (v : ℂ) :=
  Matrix.diagonal (position v) + hop L H θ v

omit [NeZero L] [NeZero H] in
theorem gauge_slope :
    Slope (fun s : ℝ => gauge L H (s*v)) (Matrix.diagonal (position v)) 0 := by
  intro i j
  by_cases h : i = j
  · subst j
    simp only [gauge,diagonal_apply_eq,position,skew_smul]
    simpa using! ((Complex.ofRealCLM.hasDerivAt (x := (0:ℝ))).mul_const
      (skew (Z (loc i.1)) v)).cexp
  simp only [gauge,diagonal_apply_ne _ h]
  exact hasDerivAt_const _ _

omit [NeZero L] [NeZero H] in
theorem block_slope : Slope
    (fun s : ℝ => blocks (fun p : Cell L H => lift (momentum θ p) (s*v)))
    (blocks fun p => omega (momentum θ p) v) 0 := by
  intro i j
  by_cases h : i.1 = j.1
  · simp only [blocks,of_apply,h,ite_true]
    exact at_zero ..
  simp only [blocks,of_apply,h,ite_false]
  exact hasDerivAt_const _ _

theorem force_start : Slope (fun s : ℝ => travel L H θ (s*v)) (force L H θ v) 0 := by
  have hz : Slope (fun _ => U L H θ) 0 0 := fun _ _ => hasDerivAt_const _ _
  have h := ((gauge_slope v).mul hz).mul (block_slope θ v)
  have he := h.right (U L H θ)ᴴ
  simp only [Complex.ofReal_zero,zero_mul,gauge_zero,Matrix.one_mul,Matrix.mul_zero,add_zero,
    lift_zero,blocks_one,Matrix.mul_one,Matrix.add_mul,
    Matrix.mul_assoc (Matrix.diagonal (position v)),Box.unitary] at he
  simp only [travel,between,moved_fourier,force,hop]
  exact he

theorem force_skew : (force L H θ v)ᴴ = -force L H θ v :=
  (force_start θ v).skew (by simp [travel_start]) (fun _ => travel_isometry ..)

theorem travel_slope (s : ℝ) : Slope (fun t : ℝ => travel L H θ (t*v))
    (force L H (angle L H θ (s*v)) v * travel L H θ (s*v)) s := by
  have h := (force_start (angle L H θ (s*v)) v).right (travel L H θ (s*v))
  intro i j
  have hd : HasDerivAt (fun t : ℝ => t-s) 1 s := (hasDerivAt_id' s).sub_const _
  have he := h i j
  simp only [travel_line] at he
  have hh := (show HasDerivAt (fun t : ℝ => travel L H θ ((s+t:ℝ)*v) i j)
      ((force L H (angle L H θ (s*v)) v * travel L H θ (s*v)) i j) (s-s) from by
        rw [sub_self]; exact he)
  simpa only [Function.comp_def,add_sub_cancel,one_smul] using!
    hh.scomp (h := fun t : ℝ => t-s) s hd

end Motion
end FCI.Box
