module

public import FCI.Mode
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Second quantisation on the full physical space

Positive one-body forms stay positive. A Gram matrix counts the occupations
of its rows. No choice of band frame is required.
-/

@[expose] public section
noncomputable section
open Finset Matrix
open scoped InnerProductSpace ComplexConjugate ComplexOrder
namespace FCI.Fock

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def energy (T : Op ι) (ψ : State ι) : ℝ := (⟪ψ, T ψ⟫_ℂ).re

theorem dΓ_expect (A : Matrix ι ι ℂ) (ψ : State ι) :
    ⟪ψ, dΓ A ψ⟫_ℂ = ∑ i, ∑ j, A i j * ⟪ann i ψ, ann j ψ⟫_ℂ := by
  simp only [dΓ, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    inner_sum, inner_smul_right, ← ann_inner]

theorem dΓ_adj (A : Matrix ι ι ℂ) : LinearMap.adjoint (dΓ A) = dΓ Aᴴ := by
  simp only [dΓ, map_sum, map_smulₛₗ, LinearMap.adjoint_comp, ann_adj, create_adj,
    conjTranspose_apply, starRingEnd_apply]
  rw [sum_comm]

theorem dΓ_pos {A : Matrix ι ι ℂ} (ha : A.PosSemidef) (ψ : State ι) :
    0 ≤ energy (dΓ A) ψ := by
  let x (s : Finset ι) (i : ι) := ann i ψ s
  have h : ⟪ψ, dΓ A ψ⟫_ℂ = ∑ s, star (x s) ⬝ᵥ A *ᵥ x s := by
    rw [dΓ_expect]
    simp only [dotProduct, mulVec, Pi.star_apply, x, PiLp.inner_apply,
      RCLike.inner_apply, mul_sum, starRingEnd_apply]
    rw [sum_comm (s := (univ : Finset (Finset ι)))]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun s _ => sum_congr rfl fun j _ => by ring
  rw [energy, h, Complex.re_sum]
  exact sum_nonneg fun s _ => ha.re_dotProduct_nonneg (x s)

theorem lift_lb {A B : Matrix ι ι ℂ} {r : ℝ} (h : (A - (r : ℂ) • B).PosSemidef)
    (ψ : State ι) : r * energy (dΓ B) ψ ≤ energy (dΓ A) ψ := by
  have h' := dΓ_pos h ψ
  unfold energy at *
  rw [dΓ_expect] at h'
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_mul, mul_assoc,
    sum_sub_distrib, ← mul_sum] at h'
  rw [Complex.sub_re, Complex.re_ofReal_mul] at h'
  rw [dΓ_expect, dΓ_expect]
  linarith

theorem count_rows {κ : Type*} [Fintype κ] (B : Matrix κ ι ℂ) (ψ : State ι) :
    energy (dΓ (Bᴴ * B)) ψ = ∑ k, ‖mode (B k) ψ‖^2 := by
  have h : ⟪ψ, dΓ (Bᴴ * B) ψ⟫_ℂ = ∑ k, ⟪mode (B k) ψ, mode (B k) ψ⟫_ℂ := by
    rw [dΓ_expect]
    simp only [mode_apply, sum_inner]
    simp only [inner_sum, inner_smul_left, inner_smul_right,
      Matrix.mul_apply, conjTranspose_apply, starRingEnd_apply, sum_mul, mul_assoc]
    rw [sum_comm (s := (univ : Finset κ))]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => mul_left_comm _ _ _
  rw [energy, h, Complex.re_sum]
  exact sum_congr rfl fun k _ =>
    (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _).symm

structure Projector (P : Matrix ι ι ℂ) : Prop where
  symm : Pᴴ = P
  idem : P * P = P

namespace Projector

variable {P : Matrix ι ι ℂ}

theorem compl (hp : Projector P) : Projector (1-P) := by
  constructor
  · rw [conjTranspose_sub, conjTranspose_one, hp.symm]
  · rw [sub_mul, one_mul, mul_sub, mul_one, hp.idem, sub_self, sub_zero]

theorem count (hp : Projector P) (ψ : State ι) :
    energy (dΓ P) ψ = ∑ i, ‖mode (P i) ψ‖^2 := by
  have h := count_rows P ψ
  rwa [hp.symm, hp.idem] at h

theorem nonneg (hp : Projector P) (ψ : State ι) : 0 ≤ energy (dΓ P) ψ := by
  rw [hp.count]
  exact sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq ι] in
theorem weight_diag (hp : Projector P) (i : ι) : (weight (P i) : ℂ) = P i i := by
  have h : (P * Pᴴ) i i = P i i := by rw [hp.symm, hp.idem]
  simp only [Matrix.mul_apply, conjTranspose_apply, ← starRingEnd_apply, Complex.mul_conj,
    Complex.normSq_eq_norm_sq] at h
  simpa only [weight, Complex.ofReal_sum] using h

theorem row (hp : Projector P) (i : ι) : weight (P i) ≤ 1 := by
  have h := hp.compl.weight_diag i
  rw [Matrix.sub_apply, Matrix.one_apply_eq, ← hp.weight_diag i] at h
  have hr := congrArg Complex.re h
  rw [Complex.ofReal_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re] at hr
  have hn : 0 ≤ weight ((1-P) i) := sum_nonneg fun _ _ => sq_nonneg _
  linarith

end Projector

theorem split (P : Matrix ι ι ℂ) (i : ι) :
    ann i = mode (P i) + mode ((1-P) i) := by
  rw [← mode_add]
  simp [mode, Matrix.sub_apply, Matrix.one_apply, ite_smul]

theorem upper_zero {P : Matrix ι ι ℂ} (hp : Projector P) {ψ : State ι}
    (h : energy (dΓ (1-P)) ψ = 0) (i : ι) : mode ((1-P) i) ψ = 0 := by
  rw [hp.compl.count, sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at h
  simpa using h i (mem_univ i)

end FCI.Fock
