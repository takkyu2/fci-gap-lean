module

public import FCI.OneCell

/-!
# Fourier coordinates for the canonical and attenuated overlaps

The two spinor components are retained in the summation. The deformation
is diagonal in this fixed physical Fourier basis, including the upper band.
-/

@[expose] public section
noncomputable section
open Finset Matrix Real
open scoped ComplexConjugate InnerProductSpace
namespace FCI.Box
open Fock _root_.FCI.Frame

variable {L H : ℕ}

def frameRad (t : Twist) := √(F t.1 t.2)
def damping (t : Twist) := √frameFloor / frameRad t

theorem frameRad_sq (t : Twist) : (frameRad t : ℂ)^2 = F t.1 t.2 := by
  rw [← Complex.ofReal_pow,frameRad,Real.sq_sqrt (positive ..).le]

theorem damping_sq (t : Twist) : 912/1000 ≤ damping t ^ 2 ∧ damping t ^ 2 ≤ 1 := by
  obtain ⟨hl,hu⟩ := Harmonic.attenuation_window t
  rw [damping,div_pow,Real.sq_sqrt (by norm_num [frameFloor] : 0 ≤ frameFloor),
    frameRad,Real.sq_sqrt (positive ..).le]
  constructor <;> linarith

def basisRow (t : Twist) (p : Orb (Cell L H)) (z : ℂ) :=
  (scale L H:ℂ) * (frameRad (momentum t p.1):ℂ)⁻¹ *
    c p.2 * theta p.2 (freq t.1 p.1.1) (freq t.2 p.1.2) z

def shrink (t : Twist) (p : Orb (Cell L H)) := damping (momentum t p.1)

def packet (t : Twist) (p : Orb (Cell L H)) := (U L H t)ᴴ p

theorem basis_diff (t : Twist) (p : Orb (Cell L H)) :
    Differentiable ℂ (basisRow t p) := (entire p.2 (freq t.1 p.1.1) (freq t.2 p.1.2)).const_mul _

theorem basis_section (t : Twist) (p : Orb (Cell L H)) : Section L H t (basisRow t p) := by
  refine ⟨basis_diff t p,fun z j => ?_⟩
  rw [basisRow,basisRow,offset,translate_theta,common_multiplier,mul_left_comm]

theorem shrink_sq (t : Twist) (p : Orb (Cell L H)) :
    912/1000 ≤ shrink t p ^ 2 ∧ shrink t p ^ 2 ≤ 1 := damping_sq _

theorem packet_coeff (t : Twist) (i j : Orb (Cell L H)) :
    packet t i j = if j.2 = i.2 then (scale L H:ℂ) * chi t i.1 (loc j.1) else 0 := by
  by_cases h : j.2 = i.2 <;> simp [packet,conjTranspose_apply,U,← starRingEnd_apply,chi_neg,h]

theorem row_decomp (t : Twist) (j : Orb (Cell L H)) (z : ℂ) :
    row t j z = ∑ i, (shrink t i : ℂ) * basisRow t i z * packet t i j := by
  rw [Fintype.sum_prod_type]
  simp only [packet_coeff,mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true]
  simp only [row,unscaled,neg_zero,zero_add,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [basisRow,shrink,damping,Complex.ofReal_div,div_eq_mul_inv]
  change _ * ((_:ℂ) * (_ * (F (momentum t k).1 (momentum t k).2:ℂ)⁻¹ * _ * _)) = _
  rw [← frameRad_sq,← inv_pow]
  ring

theorem basis_gram (t : Twist) (z w : ℂ) :
    ∑ i : Orb (Cell L H), basisRow t i z * conj (basisRow t i w) =
      (scale L H:ℂ)^2 * ∑ k : Cell L H,
        source (freq t.1 k.1) (freq t.2 k.2) w z := by
  rw [Fintype.sum_prod_type,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  change _ = _ * source (momentum t k).1 (momentum t k).2 w z
  rw [coherent_identity (momentum t k) z w,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [basisRow,map_mul,map_inv₀,Complex.conj_ofReal,← frameRad_sq,← inv_pow]
  unfold momentum
  ring

variable [NeZero L] [NeZero H]

theorem packet_orth (t : Twist) (i j : Orb (Cell L H)) :
    ∑ p, packet t i p * conj (packet t j p) = if i = j then 1 else 0 := by
  have h : ((U L H t)ᴴ * ((U L H t)ᴴ)ᴴ) i j = (1 : Hopping (Cell L H)) i j := by
    rw [conjTranspose_conjTranspose,unitary']
  simpa only [Matrix.mul_apply,conjTranspose_apply,← starRingEnd_apply,Matrix.one_apply,
    packet] using h

end FCI.Box
