module

public import FCI.FarSquare
public import FCI.Interpolation

/-!
# Exact range of the continuous sampling rows

We use the M-column interpolation chart only for uniqueness, hence no
size-dependent condition number appears in these identities.
-/

@[expose] public section
noncomputable section
open Finset Matrix
open scoped ComplexConjugate
namespace FCI.Box
open Fock _root_.FCI.Frame

variable {L H : ℕ} {t : Twist} {f : ℂ → ℂ} {v : Orb (Cell L H) → ℂ}

theorem scalar_sub (t : Twist) (v w : Orb (Cell L H) → ℂ) :
    scalar t (v-w) = scalar t v - scalar t w := by
  funext z
  simp only [scalar,Pi.sub_apply,mul_sub,sum_sub_distrib]

theorem scalar_deriv (t : Twist) (v : Orb (Cell L H) → ℂ) (z : ℂ) :
    deriv (scalar t v) z = ∑ i, deriv (row t i) z * v i :=
  (show HasDerivAt (scalar t v) _ z from
    HasDerivAt.fun_sum fun i _ => ((row_diff t i z).hasDerivAt.mul_const _)).deriv

theorem scalar_at (t : Twist) (v : Orb (Cell L H) → ℂ) (x : Cell L H) :
    scalar t v (Z (loc x)) = factor (loc x) 0 * (lower L H t *ᵥ v) (x,0) := by
  simp only [scalar,row_zero,mul_assoc,← mul_sum]
  rfl

theorem scalar_first (t : Twist) (v : Orb (Cell L H) → ℂ) (x : Cell L H) :
    deriv (scalar t v) (Z (loc x)) = factor (loc x) 1 * (lower L H t *ᵥ v) (x,1) +
      conj (Z (loc x)) * scalar t v (Z (loc x)) := by
  simp only [scalar_deriv,row_first,add_mul,sum_add_distrib,mul_assoc,← mul_sum]
  rfl

variable [NeZero L] [NeZero H]

theorem Section.represent (hf : Section L H t f) :
    ∃ v, scalar t v = f ∧ lower L H t *ᵥ v = v := by
  obtain ⟨U⟩ := chart_exists L H t
  let u := ∑ x, f (U.sites x) • U.columns x
  have h : (1-lower L H t) *ᵥ u = 0 := by
    simp only [u,Matrix.mulVec_sum,Matrix.mulVec_smul,U.low,smul_zero,sum_const_zero]
  rw [sub_mulVec,one_mulVec,sub_eq_zero] at h
  refine ⟨u,U.unique.ext (scalar_section t u) hf ?_,h.symm⟩
  intro x
  have he : scalar t u (U.sites x) =
      ∑ y, f (U.sites y) * scalar t (U.columns y) (U.sites x) := by
    simp only [u,scalar,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp [he,U.dual]

theorem scalar_kernel (h : lower L H t *ᵥ v = 0) : scalar t v = 0 := by
  obtain ⟨u,hu,hp⟩ := (scalar_section t v).represent
  have he := scalar_zero (θ := t) (v := v-u) (by rw [scalar_sub,hu,sub_self])
  rw [mulVec_sub,h,hp,zero_sub,neg_eq_zero] at he
  rw [← hu,he]
  funext z
  simp [scalar]

theorem Section.double (hf : Section L H t f)
    (hh : ∀ x : Cell L H, f (Z (loc x)) = 0)
    (hd : ∀ x : Cell L H, deriv f (Z (loc x)) = 0) : f = 0 := by
  obtain ⟨v,rfl,hp⟩ := hf.represent
  apply scalar_kernel
  funext p
  obtain ⟨x,i⟩ := p
  fin_cases i
  · exact (mul_eq_zero.mp ((scalar_at t v x).symm.trans (hh x))).resolve_left (factor_ne _ _)
  · have he := hd x
    rw [scalar_first,hh,mul_zero,add_zero] at he
    exact (mul_eq_zero.mp he).resolve_left (factor_ne _ _)

theorem upper_scalar (t : Twist) (p : Orb (Cell L H)) :
    scalar t (fun i => (1-lower L H t) i p) = 0 := by
  apply scalar_kernel
  have he : lower L H t * (1-lower L H t) = 0 := by
    rw [Matrix.mul_sub,mul_one,(lower_proj t).idem,sub_self]
  exact funext fun i => congrFun (congrFun he i) p

end FCI.Box
