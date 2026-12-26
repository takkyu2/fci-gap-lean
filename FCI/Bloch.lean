module

public import FCI.Rank
public import FCI.Physical
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The unprojected model's two-by-two Bloch symbol

All entries are absolutely convergent plane overlaps. Their common
normalisation is the real Fourier series from (O3).
-/

@[expose] public section
noncomputable section
open Matrix Real
open scoped ComplexConjugate ComplexOrder
namespace FCI.Frame

def jet (i j : Fin 2) (u : ℂ) :=
  if i = 0 then orb j (-u) else conj u * orb j (-u) + slope j

theorem jet_table (u : ℂ) :
    Matrix.of (fun i j => jet i j u) =
      !![1, -u; conj u, 1-((‖u‖^2:ℝ):ℂ)] := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [jet, orb, slope, Complex.conj_mul', sub_eq_add_neg, add_comm]

theorem jet_conj (i j : Fin 2) (u : ℂ) : conj (jet j i (-u)) = jet i j u := by
  fin_cases i <;> fin_cases j <;> simp [jet, orb, slope, mul_comm]

theorem phase_conj (x y : ℝ) (z : Site) : conj (phase x y (-z)) = phase x y z := by
  have hp : parity (-z) = parity z := by simp [parity]
  rw [phase, phase, hp, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  simp
  ring

theorem phase_re (x y : ℝ) (z : Site) :
    (phase x y z).re = parity z * cos (z.1*x+z.2*y) := by
  rw [phase, Complex.re_ofReal_mul, Complex.exp_re]
  simp
  left
  rw [← neg_add_rev, Real.cos_neg]

def overlap (x y : ℝ) (i j : Fin 2) (z : Site) :=
  phase x y z * (q^(m z):ℝ) * jet i j (Z z)

theorem wave_zero (x y : ℝ) (z : Site) :
    wave x y z 0 = phase x y z * (q^(m z):ℝ) := by
  rw [wave, ← decay, Complex.ofReal_exp]
  simp [expo, neg_div]

theorem overlap_sum (x y : ℝ) (i j : Fin 2) :
    HasSum (overlap x y i j) (G x y i j) := by
  unfold overlap
  by_cases h : i = 0
  · simpa only [G, Matrix.of_apply, ite_eq_left h, theta, part, zero_sub, wave_zero,
      jet] using (part_sum j x y 0).hasSum
  · simpa only [G, Matrix.of_apply, ite_eq_right h, gradient, zero_sub, wave_zero,
      jet] using (gradient_sum j x y 0).hasSum

theorem G_hermitian (x y : ℝ) : (G x y).IsHermitian := by
  apply Matrix.ext
  intro i j
  have hm (z : Site) : m (-z) = m z := by simp [m]
  rw [conjTranspose_apply, ← starRingEnd_apply, ← (overlap_sum x y j i).tsum_eq,
    ← (overlap_sum x y i j).tsum_eq, ← tsum_comp_neg (overlap x y j i), Complex.conj_tsum]
  apply tsum_congr
  intro z
  rw [overlap, Z_neg, hm, map_mul, map_mul, phase_conj, Complex.conj_ofReal, jet_conj]
  rfl

theorem pg : p₁*g = 1 := by
  rw [p₁, g]
  have hp := Real.pi_pos
  field_simp

def weighted (x y : ℝ) :=
  ((1-p₁:ℝ):ℂ)*G x y 0 0 + (p₁:ℂ)*G x y 1 1

theorem weighted_re (x y : ℝ) : (weighted x y).re = F x y := by
  have hs := ((overlap_sum x y 0 0).mul_left ((1-p₁:ℝ):ℂ)).add
    ((overlap_sum x y 1 1).mul_left (p₁:ℂ))
  rw [weighted, ← hs.tsum_eq, Complex.re_tsum hs.summable, F]
  apply tsum_congr
  intro z
  have e : jet 1 1 (Z z) = ↑(1-g*m z:ℝ) := by
    simp [jet, orb, slope, Complex.conj_mul', ← Complex.ofReal_pow, Z_norm, sub_eq_add_neg,
      add_comm]
  rw [overlap, overlap, e, show jet 0 0 (Z z) = 1 by simp [jet, orb], mul_one]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, phase_re, term, coefficient]
  linear_combination -(parity z * cos (z.1*x+z.2*y) * q^m z * (m z : ℝ)) * pg

theorem weighted_eq (x y : ℝ) : weighted x y = ↑(F x y) := by
  have ht (i : Fin 2) : conj (G x y i i) = G x y i i := (G_hermitian x y).apply i i
  rw [← weighted_re, eq_comm, ← Complex.conj_eq_iff_re]
  simp only [weighted, map_add, map_mul, Complex.conj_ofReal, ht]

theorem scaled_trace (x y : ℝ) : (scaled x y).trace = (F x y : ℂ) := by
  have h0 : (c 0:ℂ)^2 = ↑(1-p₁:ℝ) := by
    rw [← Complex.ofReal_pow]
    simp [c, Real.sq_sqrt (show 0 ≤ 1-p₁ by linarith [weight_range.2])]
  have h1 : (c 1:ℂ)^2 = ↑p₁ := by
    rw [← Complex.ofReal_pow]
    simp [c, Real.sq_sqrt (show 0 ≤ p₁ by linarith [weight_range.1])]
  rw [← weighted_eq, weighted, ← h0, ← h1, trace_fin_two]
  simp only [scaled, Matrix.of_apply]
  ring

theorem P_trace (x y : ℝ) : (P x y).trace = 1 := by
  rw [P, trace_smul, scaled_trace, smul_eq_mul, inv_mul_cancel₀]
  exact Complex.ofReal_ne_zero.mpr (positive x y).ne'

theorem P_det (x y : ℝ) : (P x y).det = 0 := by
  have hd := G_det x y
  rw [det_fin_two] at hd ⊢
  simp only [P, Matrix.smul_apply, scaled, Matrix.of_apply, smul_eq_mul]
  linear_combination (F x y:ℂ)⁻¹^2 * (c 0:ℂ)^2 * (c 1:ℂ)^2 * hd

theorem idempotent {M : Two} (ht : M.trace = 1) (hd : M.det = 0) : M * M = M := by
  rw [det_fin_two] at hd
  rw [trace_fin_two] at ht
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  have bin (k : Fin 2) : k = 0 ∨ k = 1 := by omega
  rcases bin i with rfl|rfl <;> rcases bin j with rfl|rfl
  · linear_combination M 0 0 * ht - hd
  · linear_combination M 0 1 * ht
  · linear_combination M 1 0 * ht
  · linear_combination M 1 1 * ht - hd

theorem P_proj (x y : ℝ) : FCI.Fock.Projector (P x y) := by
  refine ⟨?_, idempotent (P_trace x y) (P_det x y)⟩
  apply Matrix.ext
  intro i j
  have h' : conj (G x y j i) = G x y i j := (G_hermitian x y).apply i j
  simp only [P, conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, scaled, Matrix.of_apply,
    ← starRingEnd_apply, map_mul, map_inv₀, Complex.conj_ofReal, h']
  ring

theorem rank_of_proj {ι : Type*} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℂ}
    (hb : FCI.Fock.Projector B) : (B.rank : ℂ) = B.trace := by
  have hi : IsIdempotentElem B.toLin' := by
    change B.toLin'.comp B.toLin' = _
    rw [← Matrix.toLin'_mul, hb.idem]
  rw [← Matrix.trace_toLin'_eq, ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr hi).trace]
  rfl

theorem rank_one (x y : ℝ) : (P x y).rank = 1 := by
  have h := rank_of_proj (P_proj x y)
  rw [P_trace] at h
  exact_mod_cast h

theorem dispersion_bounds (x y : ℝ) : 5 ≤ dispersion x y ∧ dispersion x y ≤ 7 := by
  unfold dispersion
  constructor <;> linarith [neg_one_le_cos x, neg_one_le_cos y, cos_le_one x, cos_le_one y]

theorem h_lower (x y : ℝ) : (h x y - (5:ℂ) • (1-P x y)).PosSemidef := by
  have p := (P_proj x y).compl
  have hs := posSemidef_conjTranspose_mul_self (1 - P x y)
  rw [p.symm, p.idem] at hs
  rw [h, ← sub_smul]
  exact hs.smul (by
    apply Complex.nonneg_iff.mpr
    norm_num
    linarith [(dispersion_bounds x y).1])

end FCI.Frame
