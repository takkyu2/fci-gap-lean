module

public import FCI.Bose.Hop

/-!
# Positivity, Gram energy and the empty upper-band criterion
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose
open Fock

open Matrix
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem hop_pos {A : Matrix ι ι ℂ} (ha : A.PosSemidef) (ψ : State ι) :
    0 ≤ energy (hop A) ψ := by
  let x (s : Finset ι) (i : ι) := lower i ψ s
  have h : ⟪ψ, hop A ψ⟫_ℂ = ∑ s, star (x s) ⬝ᵥ A *ᵥ x s := by
    rw [hop_expect]
    simp only [dotProduct, mulVec, Pi.star_apply, x, PiLp.inner_apply,
      RCLike.inner_apply, mul_sum, starRingEnd_apply]
    rw [sum_comm (s := (univ : Finset (Finset ι)))]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun s _ => sum_congr rfl fun j _ => by ring
  rw [energy, h, Complex.re_sum]
  exact sum_nonneg fun s _ => ha.re_dotProduct_nonneg (x s)

theorem lift_lb {A B : Matrix ι ι ℂ} {r : ℝ} (h : (A - (r : ℂ) • B).PosSemidef)
    (ψ : State ι) : r * energy (hop B) ψ ≤ energy (hop A) ψ := by
  have h' := hop_pos h ψ
  unfold energy at *
  rw [hop_expect] at h'
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_mul, mul_assoc,
    sum_sub_distrib, ← mul_sum] at h'
  rw [Complex.sub_re, Complex.re_ofReal_mul] at h'
  rw [hop_expect, hop_expect]
  linarith

theorem count_rows {κ : Type*} [Fintype κ] (B : Matrix κ ι ℂ) (ψ : State ι) :
    energy (hop (Bᴴ * B)) ψ = ∑ k, ‖row (B k) ψ‖^2 := by
  have h : ⟪ψ, hop (Bᴴ * B) ψ⟫_ℂ = ∑ k, ⟪row (B k) ψ, row (B k) ψ⟫_ℂ := by
    rw [hop_expect]
    simp only [row_apply, sum_inner]
    simp only [inner_sum, inner_smul_left, inner_smul_right,
      Matrix.mul_apply, conjTranspose_apply, starRingEnd_apply, sum_mul, mul_assoc]
    rw [sum_comm (s := (univ : Finset κ))]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => mul_left_comm _ _ _
  rw [energy, h, Complex.re_sum]
  exact sum_congr rfl fun k _ =>
    (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _).symm


theorem projector_count {P : Matrix ι ι ℂ} (hp : Projector P) (ψ : State ι) :
    energy (hop P) ψ = ∑ i, ‖row (P i) ψ‖^2 := by
  have h := count_rows P ψ
  rwa [hp.symm,hp.idem] at h

theorem row_add (v w : ι → ℂ) : row (fun i => v i + w i) = row v + row w := by
  simp [row, add_smul, sum_add_distrib]

theorem row_split (P : Matrix ι ι ℂ) (i : ι) :
    lower i = row (P i) + row ((1-P) i) := by
  rw [← row_add]
  simp [row, Matrix.sub_apply, Matrix.one_apply, ite_smul]

def Low {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℂ) (ψ : State ι) :=
  ∀ i, row ((1-P) i) ψ = 0

theorem empty_upper {P : Matrix ι ι ℂ} (hp : Projector P) {ψ : State ι} :
    energy (hop (1-P)) ψ = 0 ↔ Low P ψ := by
  rw [projector_count hp.compl, sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp [Low]

variable {P : Matrix ι ι ℂ} {ψ : State ι}

theorem Low.project (h : Low P ψ) (i : ι) : row (P i) ψ = lower i ψ := by
  rw [row_split P,LinearMap.add_apply,h i,add_zero]

theorem Low.removal (h : Low P ψ) (i : ι) : Low P (lower i ψ) := by
  intro j
  rw [row_lower,h j,map_zero]

theorem Low.row (h : Low P ψ) (v : ι → ℂ) : Low P (Bose.row v ψ) := by
  intro j
  rw [row_comm,h j,map_zero]

end FCI.Bose
