module

public import FCI.Bose.Normalizer
public import FCI.Bose.Kinetic

/-!
# The hard-core hopping symbol has one flat band and one band in [2,4]
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose
open Fock

open _root_.FCI.Frame
variable {L H : ℕ} {x y : ℝ} {z w u : ℂ} {i j : Site} {α β : Fin 2}

open Matrix

open scoped ComplexOrder

theorem denominator (x y : ℝ) : 0 < normalizer x y :=
  lt_trans (by norm_num) (normalization x y).1

theorem band_trace (x y : ℝ) : (band x y).trace = 1 := by
  rw [band,trace_smul,trace_real,smul_eq_mul,inv_mul_cancel₀]
  exact Complex.ofReal_ne_zero.mpr (denominator x y).ne'

theorem band_det (x y : ℝ) : (band x y).det = 0 := by
  rw [band,Matrix.det_smul,gram_det,mul_zero]

theorem band_proj (x y : ℝ) : Projector (band x y) := by
  refine ⟨?_,idempotent (band_trace x y) (band_det x y)⟩
  apply Matrix.ext
  intro i j
  have he : conj (gram x y j i) = gram x y i j := (gram_hermitian x y).apply i j
  simp only [band,conjTranspose_apply,Matrix.smul_apply,smul_eq_mul,
    ← starRingEnd_apply,map_mul,map_inv₀,Complex.conj_ofReal,he]

theorem band_rank (x y : ℝ) : (band x y).rank = 1 := by
  have h := rank_of_proj (band_proj x y)
  rw [band_trace] at h
  exact_mod_cast h

theorem energy_range (x y : ℝ) :
    2 ≤ spread x y ∧ spread x y ≤ 4 := by
  unfold spread
  constructor <;> linarith [neg_one_le_cos x,neg_one_le_cos y,cos_le_one x,cos_le_one y]

theorem kinetic_lower (x y : ℝ) :
    (kinetic x y - (2:ℂ) • (1-band x y)).PosSemidef := by
  have p := (band_proj x y).compl
  have hs := posSemidef_conjTranspose_mul_self (1-band x y)
  rw [p.symm,p.idem] at hs
  rw [kinetic,← sub_smul]
  exact hs.smul (by
    apply Complex.nonneg_iff.mpr
    norm_num
    linarith [(energy_range x y).1])

theorem kinetic_self (x y : ℝ) : (kinetic x y)ᴴ = kinetic x y := by
  rw [kinetic,conjTranspose_smul,(band_proj x y).compl.symm]
  simp

theorem kinetic_flat (x y : ℝ) : kinetic x y * band x y = 0 := by
  rw [kinetic,smul_mul_assoc,sub_mul,one_mul,(band_proj x y).idem,sub_self,smul_zero]

end FCI.Bose
