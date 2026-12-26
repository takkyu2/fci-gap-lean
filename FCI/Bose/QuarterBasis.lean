module

public import FCI.Bose.QuarterSeed
public import FCI.Bose.Slater

/-!
# A quarter-weight basis with distinct horizontal characters
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose
open Fock
open _root_.FCI.Frame Box
variable {L H N : ℕ}

def family (L H N : ℕ) (z : ℂ) (i : Fin N) :=
  Complex.exp (-conj (deltaY L H i)*z/4) * seed L H (z+deltaY L H i)

theorem shift_family {d : ℂ} (h : ∀ z, seed L H (z+d) =
    Complex.exp (exponent d z/4)*seed L H z) (z : ℂ) (i : Fin N) :
    family L H N (z+d) i =
      Complex.exp (exponent d z/4) * Complex.exp (skew d (deltaY L H i)/4) * family L H N z i := by
  rw [family,family,add_right_comm z d, h,← mul_assoc,← mul_assoc,
    ← Complex.exp_add,← Complex.exp_add,← Complex.exp_add,skew,exponent,exponent]
  congr 2
  ring

theorem family_diff (L H N : ℕ) [NeZero H] :
    Differentiable ℂ (family L H N) := by
  rw [differentiable_pi]
  intro i
  exact (((differentiable_const (-conj (deltaY L H i))).mul differentiable_id).div_const 4).cexp.mul
    ((seed_diff L H).comp (differentiable_id.add_const _))

theorem family_ne (L H : ℕ) [NeZero H] (i : Fin N) : family L H N (-deltaY L H i) i ≠ 0 := by
  rw [family, neg_add_cancel]
  exact mul_ne_zero (Complex.exp_ne_zero _) (seed_zero L H)

theorem substep_skew (L H : ℕ) [NeZero H] :
    skew (stepX H) (offset L H (0,1)) = 8*π*Complex.I := by
  rw [skew_eq,Complex.conj_ofReal, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul,add_zero,subcell_area]
  push_cast
  ring

theorem family_substep (L H : ℕ) [NeZero H] (z : ℂ) (i : Fin N) :
    family L H N (z+stepX H) i =
      Complex.exp (exponent (stepX H) z/4) * root i * family L H N z i := by
  have hs (w) : seed L H (w+stepX H) =
      Complex.exp (exponent (stepX H) w/4)*seed L H w := by
    simpa using seed_horizontal L H w 1
  rw [shift_family hs,delta_skew,substep_skew,root]
  congr 3
  ring

theorem family_quarter [NeZero H] (hm : L*H = 4*N) : QuarterRow L H (family L H N) := by
  refine ⟨family_diff L H N,?_,?_⟩
  · have hs (w) : seed L H (w+offset L H (1,0)) =
        Complex.exp (exponent (offset L H (1,0)) w/4)*seed L H w := by
      rw [first_subcell L H hm,seed_horizontal]
    intro z
    funext i
    rw [Pi.smul_apply,smul_eq_mul,shift_family hs,delta_skew,skew_offset,
      show wedge (1,0) (0,1) = 1 by decide, Int.cast_one, one_mul,
      show (L:ℂ)*H = 4*N by exact_mod_cast hm]
    have he : Complex.exp ((i.val:ℂ)/N*(2*π*Complex.I*(4*N))/4) = 1 := by
      rw [← root_order i,root,← Complex.exp_nat_mul]
      congr 1
      ring
    rw [he,mul_one]
  · intro z
    funext i
    rw [Pi.smul_apply,smul_eq_mul,shift_family (seed_vertical L H),delta_skew,skew_offset,
      show wedge (0,1) (0,1) = 0 by decide]
    simp


end FCI.Bose
