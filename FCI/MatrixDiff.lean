module

public import FCI.Transition
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Real twist derivatives of rectangular complex matrices
-/

@[expose] public section
noncomputable section
open scoped ContDiff ComplexConjugate
open Finset Matrix
namespace FCI.Berry
open Box

variable {U V W : Type*}

def dir (d : Twist) (a : Twist → ℂ) (t : Twist) : ℂ := fderiv ℝ a t d

variable {a : Twist → ℂ} {A : Twist → Matrix U V ℂ} {B : Twist → Matrix V W ℂ}

theorem smooth_deriv (ha : ContDiff ℝ ∞ a) (d : Twist) :
    ContDiff ℝ ∞ (dir d a) :=
  (ha.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem Smooth.deriv (ha : Smooth A) (d : Twist) : Smooth (D d A) :=
  fun i j => smooth_deriv (ha i j) d

theorem second (ha : ContDiff ℝ ∞ a) (d e t : Twist) :
    dir d (dir e a) t = fderiv ℝ (fderiv ℝ a) t d e := by
  have hh := ((ha.fderiv_right (m := ∞) (by simp)).differentiable
    (by simp) t).hasFDerivAt.clm_apply (hasFDerivAt_const e t (𝕜 := ℝ))
  unfold dir
  rw [hh.fderiv]
  simp

theorem mixed (ha : Smooth A) (d e t : Twist) :
    D d (D e A) t = D e (D d A) t := by
  ext i j : 1
  change dir d (dir e (fun x => A x i j)) t = dir e (dir d (fun x => A x i j)) t
  rw [second (ha i j),second (ha i j)]
  exact (ha i j).contDiffAt.isSymmSndFDerivAt (by simp) d e

theorem Smooth.adj (ha : Smooth A) : Smooth (fun t => (A t)ᴴ) :=
  fun i j => Complex.conjCLE.contDiff.comp (ha j i)

theorem Smooth.mul [Fintype V] (ha : Smooth A) (hb : Smooth B) :
    Smooth (fun t => A t * B t) := by
  intro i k
  simp only [Matrix.mul_apply]
  exact ContDiff.sum fun j _ => (ha i j).mul (hb j k)

theorem deriv_sum {J : Type*} [Fintype J] {f : J → Twist → ℂ}
    (hf : ∀ j, ContDiff ℝ ∞ (f j)) (d t : Twist) :
    dir d (fun x => ∑ j, f j x) t = ∑ j, dir d (f j) t := by
  unfold dir
  rw [fderiv_fun_sum fun j _ => (hf j).differentiable (by simp) t,
    _root_.sum_apply]

theorem deriv_mul {b : Twist → ℂ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (d t : Twist) :
    dir d (fun x => a x * b x) t = dir d a t * b t + a t * dir d b t := by
  unfold dir
  rw [fderiv_fun_mul (ha.differentiable (by simp) t) (hb.differentiable (by simp) t)]
  simp [mul_comm,add_comm]

theorem D_mul [Fintype V] (ha : Smooth A) (hb : Smooth B) (d t : Twist) :
    D d (fun x => A x * B x) t = D d A t * B t + A t * D d B t := by
  ext i k : 1
  simp only [D,of_apply,Matrix.mul_apply,Matrix.add_apply,← sum_add_distrib]
  change dir d (fun x => ∑ j, A x i j * B x j k) t = _
  rw [deriv_sum (fun j => (ha i j).mul (hb j k))]
  exact sum_congr rfl fun j _ => deriv_mul (ha i j) (hb j k) d t

variable [Fintype U] {C : Twist → Matrix U U ℂ}

theorem Smooth.tr (hc : Smooth C) : ContDiff ℝ ∞ (fun x => (C x).trace) := by
  simp only [Matrix.trace,Matrix.diag_apply]
  exact ContDiff.sum fun j _ => hc j j

theorem deriv_tr (hc : Smooth C) (d t : Twist) :
    dir d (fun x => (C x).trace) t = (D d C t).trace :=
  deriv_sum (fun j => hc j j) d t

variable [DecidableEq U]

theorem Smooth.det (hc : Smooth C) : ContDiff ℝ ∞ (fun x => (C x).det) := by
  simp only [Matrix.det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => hc (σ i) i)

theorem Smooth.inv (hc : Smooth C) (hn : ∀ t, IsUnit (C t).det) :
    Smooth (fun t => (C t)⁻¹) := by
  intro i j
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,
    Matrix.adjugate_apply]
  apply (hc.det.inv fun t => (hn t).ne_zero).mul
  apply Smooth.det
  intro k l
  by_cases he : k = j
  · subst k
    simpa using (contDiff_const (𝕜 := ℝ) (E := Twist) (n := ∞)
      (c := (Pi.single i 1 : U → ℂ) l))
  · simpa [Matrix.updateRow_ne he] using hc k l

end FCI.Berry
