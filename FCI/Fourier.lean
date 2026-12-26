module

public import FCI.Bloch
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Twisted Fourier basis, with all cells carrying the same charge

The convention is exp(-ikn) with k=(2πl+θ)/L. Negative displacements
are allowed, so the extension to all windings uses the same character.
-/

@[expose] public section
noncomputable section
open Matrix Real Finset
open scoped ComplexConjugate
namespace FCI.Box

open _root_.FCI.Frame
open Fock (Hopping)

@[simp] theorem cis_norm (t : ℝ) : ‖cis t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
@[simp] theorem cis_zero : cis 0 = 1 := by simp [cis]
theorem cis_add (t s : ℝ) : cis (t+s) = cis t * cis s := by
  rw [cis, cis, cis, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem cis_neg (t : ℝ) : cis (-t) = conj (cis t) := by
  simp [cis, ← Complex.exp_conj]

theorem cis_pow (t : ℝ) (n : ℕ) : cis t ^ n = cis (n*t) := by
  rw [cis, cis, ← Complex.exp_nat_mul, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc]

theorem cis_one (r : ℤ) : cis (2*π*r) = 1 := by
  simp only [cis, Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_ofNat]
  rw [mul_comm _ (r:ℂ), mul_assoc, Complex.exp_int_mul_two_pi_mul_I]

theorem sum_cis {L : ℕ} [NeZero L] {r : ℤ} (hne : r ≠ 0) (hl : r.natAbs < L)
    (θ : ℝ) : ∑ k : Fin L, cis (freq θ k * r) = 0 := by
  let t := 2*π*(r:ℝ)/L
  have hp : 0 < (L:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have he : cis t ≠ 1 := by
    intro h
    obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp h
    have heq : t = (n:ℝ)*(2*π) := by
      apply Complex.ofReal_injective
      push_cast
      apply mul_right_cancel₀ Complex.I_ne_zero
      rwa [mul_assoc]
    have hh : (r:ℝ) = L*(n:ℝ) := by
      have h1 := (div_eq_iff hp.ne').mp heq
      apply mul_left_cancel₀ (show (2:ℝ)*π ≠ 0 by positivity)
      rw [h1]
      ring
    have hd : (L:ℤ) ∣ r := ⟨n, by exact_mod_cast hh⟩
    exact hne (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by simpa))
  have ht : cis t ^ L = 1 := by
    rw [cis_pow, show (L:ℝ)*t = 2*π*r by unfold t; field_simp, cis_one]
  have ef (k : Fin L) : cis (freq θ k*r) = cis (θ/L*r) * cis t ^ k.val := by
    rw [cis_pow, ← cis_add, freq]
    congr 1
    unfold t
    ring
  simp_rw [ef]
  rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun k => cis t ^ k),
    geom_sum_eq he, ht, sub_self, zero_div, mul_zero]

variable {L H : ℕ}

theorem chi_add (θ : Twist) (k : Cell L H) (s z : Site) :
    chi θ k (s+z) = chi θ k s * chi θ k z := by
  simp only [chi, Prod.fst_add, Prod.snd_add, Int.cast_add, mul_add, cis_add]
  ring

theorem chi_neg (θ : Twist) (k : Cell L H) (z : Site) :
    chi θ k (-z) = conj (chi θ k z) := by
  simp only [chi, Prod.fst_neg, Prod.snd_neg, Int.cast_neg, mul_neg, cis_neg, map_mul]

theorem chi_phase (θ : Twist) (k : Cell L H) (z : Site) :
    phase (freq θ.1 k.1) (freq θ.2 k.2) z = parity z * chi θ k (-z) := by
  unfold phase chi
  rw [← cis_add, cis]
  simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_neg]
  congr 3
  ring

@[simp] theorem chi_zero (θ : Twist) (k : Cell L H) : chi θ k 0 = 1 := by simp [chi]

variable [NeZero L] [NeZero H]

theorem chi_sum (θ : Twist) (z : Site) (hx : z.1.natAbs < L) (hy : z.2.natAbs < H) :
    ∑ k : Cell L H, chi θ k z = if z = 0 then (L:ℂ)*H else 0 := by
  by_cases h : z = 0
  · subst z
    simp [Cell]
  rw [ite_eq_right h, Fintype.sum_prod_type]
  simp only [chi, ← mul_sum, ← sum_mul]
  by_cases h' : z.1 = 0
  · have h'' : z.2 ≠ 0 := fun hh => h (Prod.ext h' hh)
    rw [sum_cis h'' hy, mul_zero]
  · rw [sum_cis h' hx, zero_mul]

theorem scale_sq : (scale L H:ℂ)^2 * ((L:ℂ)*H) = 1 := by
  have hp : 0 < (L:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hq : 0 < (H:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne H)
  rw [← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, scale, inv_pow, Real.sq_sqrt (by positivity),
    inv_mul_cancel₀ (by positivity)]
  simp

theorem chi_orth (θ : Twist) (x y : Cell L H) :
    ∑ k : Cell L H, chi θ k (-loc x) * conj (chi θ k (-loc y)) =
      if x = y then (L:ℂ)*H else 0 := by
  have hh (k : Cell L H) : conj (chi θ k (-loc y)) = chi θ k (loc y) := by
    rw [← chi_neg, neg_neg]
  simp_rw [hh, ← chi_add]
  rw [chi_sum θ _ (by simp [loc]; omega) (by simp [loc]; omega)]
  have h : -loc x + loc y = 0 ↔ x = y := by
    simp [loc, Prod.ext_iff, Fin.ext_iff]
    omega
  simp [h]

theorem unitary (θ : Twist) : U L H θ * (U L H θ)ᴴ = 1 := by
  apply Matrix.ext
  rintro ⟨x,i⟩ ⟨y,j⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  simp only [U, Matrix.of_apply, conjTranspose_apply, ← starRingEnd_apply, apply_ite
    (starRingEnd ℂ), map_zero, map_mul, Complex.conj_ofReal, ite_mul, zero_mul,
    sum_ite_eq, mem_univ, ite_true, Prod.mk.injEq]
  by_cases h : j = i
  · subst j
    simp only [ite_true, and_true]
    have ht (u v : ℂ) : (scale L H:ℂ)*u*((scale L H:ℂ)*v) =
        (scale L H:ℂ)^2*(u*v) := by ring
    simp_rw [ht]
    rw [← mul_sum, chi_orth, mul_ite, scale_sq, mul_zero]
  · simp [h, Ne.symm h]

theorem unitary' (θ : Twist) : (U L H θ)ᴴ * U L H θ = 1 :=
  mul_eq_one_comm.mp (unitary θ)

end FCI.Box
