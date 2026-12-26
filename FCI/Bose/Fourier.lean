module

public import FCI.Bose.Evaluate

/-!
# The Fourier frame and its contraction to the two-site sample rule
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

open Box
variable {N n : ℕ} {θ : Twist} {ψ : Space L H} {p : Orb (Cell L H)}

theorem coherent_identity (t : Twist) (z w : ℂ) :
    source t.1 t.2 w z =
      ∑ i : Fin 2, (normalizer t.1 t.2:ℂ)⁻¹ * periodize i t.1 t.2 z *
        (conj (periodize i t.1 t.2 w) / 2) := by
  have he := congrFun (source_sheet t w).interpolate.1 z
  rw [synth,Fintype.sum_prod_type,Box.cell_singleton] at he
  refine he.symm.trans (sum_congr rfl fun i _ => ?_)
  rw [values,assay,Box.cell_singleton,← source_value]
  simp [loc,scale,chi,cis,freq,tile,scalar,parity,div_eq_mul_inv,mul_assoc,
    show pos (0,0) = 0 from pos_zero,mul_comm]

def radius (t : Twist) := √(2*normalizer t.1 t.2)
def damping (t : Twist) := √(2*919/1000) / radius t
def contactScale := √(919/1000/2)

theorem radius_sq (t : Twist) : (radius t : ℂ)^2 = 2 * normalizer t.1 t.2 := by
  have h := denominator t.1 t.2
  rw [← Complex.ofReal_pow,radius,Real.sq_sqrt (by positivity)]
  push_cast; rfl

theorem damping_sq (t : Twist) : 79/100 ≤ damping t ^ 2 ∧ damping t ^ 2 ≤ 1 := by
  have h := denominator t.1 t.2
  rw [damping,div_pow,Real.sq_sqrt (by norm_num),radius,Real.sq_sqrt (by positivity)]
  rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor <;> linarith [normalization t.1 t.2]

def basisRow (t : Twist) (p : Orb (Cell L H)) (z : ℂ) :=
  (scale L H:ℂ) * (radius (momentum t p.1):ℂ)⁻¹ *
    periodize p.2 (freq t.1 p.1.1) (freq t.2 p.1.2) z

def shrink (t : Twist) (p : Orb (Cell L H)) := damping (momentum t p.1)

theorem basis_diff (t : Twist) (p : Orb (Cell L H)) :
    Differentiable ℂ (basisRow t p) :=
  (periodize_diff p.2 (freq t.1 p.1.1) (freq t.2 p.1.2)).const_mul _

theorem basis_section (t : Twist) (p : Orb (Cell L H)) : Sheet L H t (basisRow t p) := by
  refine ⟨basis_diff t p,fun z j => ?_⟩
  rw [basisRow,basisRow,offset,← pos_turn,translate_periodize,seam_common,mul_left_comm]

theorem row_decomp (t : Twist) (j : Orb (Cell L H)) (z : ℂ) :
    (contactScale:ℂ) * assay t j z =
      ∑ i, (shrink t i : ℂ) * basisRow t i z * packet t i j := by
  rw [Fintype.sum_prod_type]
  simp only [packet_coeff,mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true]
  simp only [assay,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [basisRow,shrink,damping,Complex.ofReal_div,div_eq_mul_inv,
    show √(2*919/1000) = 2*contactScale by
      rw [contactScale]; nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ)*919/1000),
        Real.sq_sqrt (by norm_num : 0 ≤ (919:ℝ)/1000/2),Real.sqrt_nonneg ((919:ℝ)/1000/2),
        Real.sqrt_nonneg ((2:ℝ)*919/1000)]]
  rw [Complex.ofReal_mul,Complex.ofReal_ofNat]
  have h := radius_sq (momentum t k)
  have hn := Complex.ofReal_ne_zero.mpr (denominator (momentum t k).1 (momentum t k).2).ne'
  have hr : (radius (momentum t k):ℂ) ≠ 0 := fun he => by
    rw [he,zero_pow (by decide)] at h
    exact hn (by simpa using h.symm)
  unfold momentum at *
  field_simp
  rw [h]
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
  simp only [basisRow,map_mul,map_inv₀,Complex.conj_ofReal]
  rw [show (normalizer (momentum t k).1 (momentum t k).2:ℂ) =
    (radius (momentum t k):ℂ)^2 / 2 by rw [radius_sq]; ring,inv_div,div_eq_mul_inv,← inv_pow]
  unfold momentum
  ring

end FCI.Bose
