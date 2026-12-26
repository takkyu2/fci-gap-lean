module

public import FCI.Bose.Cap.Sampled

/-!
# Local weighted shifts on finite Bose occupations
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Loss
open Canonical Cap Hol
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : ℕ}
    {i j : ι} {v w : Ket ι K} {s u : Config ι K} {S T : Finset ι}
    {d e : ℤ} {A B : Act ι K} {a b : ℝ}

abbrev Digit (K : ℕ) := Fin (K+1)

def stepAt (i : ι) (l : Digit K) : Config ι K := Pi.single i l

def shift (i : ι) (l : Digit K) (f : Digit K → ℂ) : Act ι K where
  toFun v := WithLp.toLp 2 fun s => f (s i)*v (s+stepAt i l)
  map_add' v w := by apply PiLp.ext; intro s; simp [mul_add]
  map_smul' b v := by apply PiLp.ext; intro s; simp [mul_left_comm]

theorem shift_at (i : ι) (l : Digit K) (f : Digit K → ℂ) (v : Ket ι K) (s : Config ι K) :
    shift i l f v s = f (s i)*v (s+stepAt i l) := rfl

def flipWeight (l : Digit K) (f : Digit K → ℂ) (n : Digit K) := conj (f (n-l))

theorem shift_adj (i : ι) (l : Digit K) (f : Digit K → ℂ) :
    LinearMap.adjoint (shift i l f) = shift i (-l) (flipWeight l f) := by
  apply LinearMap.ext
  intro v
  apply ext_inner_right ℂ
  intro w
  rw [LinearMap.adjoint_inner_left,PiLp.inner_apply,PiLp.inner_apply]
  refine Fintype.sum_equiv (Equiv.addRight (stepAt i l)) _ _ fun s => ?_
  simp only [Equiv.coe_addRight,shift_at,flipWeight,Pi.add_apply,stepAt,Pi.single_eq_same,add_sub_cancel_right,
    Pi.single_neg,add_neg_cancel_right,RCLike.inner_apply,map_mul,starRingEnd_self_apply]
  ring

theorem commute_shift (h : i ≠ j) (l k : Digit K) (f g : Digit K → ℂ) (v : Ket ι K) :
    shift i l f (shift j k g v) = shift j k g (shift i l f v) := by
  apply PiLp.ext
  intro s
  simp only [shift_at,stepAt,Pi.add_apply,Pi.single_eq_of_ne h,Pi.single_eq_of_ne h.symm,add_zero]
  rw [add_right_comm s,mul_left_comm]

end FCI.Bose.Loss
