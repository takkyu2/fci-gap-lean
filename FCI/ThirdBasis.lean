module

public import FCI.ThetaSeed

/-!
# N translates of the one-flux section

They have the same full quasiperiods and distinct characters on a
horizontal substep. No choice of a Bloch gauge enters.
-/

@[expose] public section
noncomputable section
open Real
open scoped ComplexConjugate
namespace FCI.Box
open _root_.FCI.Frame

variable {L H N : ℕ}

def deltaY (L H : ℕ) (i : Fin N) := ((i.val:ℂ)/N) * offset L H (0,1)

def family (L H N : ℕ) (z : ℂ) (i : Fin N) :=
  Complex.exp (-conj (deltaY L H i)*z/3) * seed L H (z+deltaY L H i)

def root (i : Fin N) := Complex.exp ((i.val:ℂ)*(2*π*Complex.I)/N)

theorem root_injective (N : ℕ) : Function.Injective (@root N) := by
  intro i j h
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt).ne'
  rw [root, root,← div_eq_one_iff_eq (Complex.exp_ne_zero _),← Complex.exp_sub] at h
  obtain ⟨m,hm⟩ := Complex.exp_eq_one_iff.mp h
  have he : (i.val:ℂ) - j.val = (N:ℂ)*(m:ℂ) := by
    rw [← sub_div,div_eq_iff hn] at hm
    apply mul_right_cancel₀ (show 2*(π:ℂ)*Complex.I ≠ 0 from
      mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr pi_pos.ne')) Complex.I_ne_zero)
    linear_combination hm
  have hd : (N:ℤ) ∣ (i.val:ℤ)-j.val := ⟨m, by exact_mod_cast he⟩
  have hh := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by simp; omega)
  exact Fin.ext (by omega)

theorem root_order (i : Fin N) : root i ^ N = 1 := by
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt).ne'
  rw [root, ← Complex.exp_nat_mul,mul_div_cancel₀ _ hn]
  exact Complex.exp_nat_mul_two_pi_mul_I _

theorem shift_family {d : ℂ} (h : ∀ z, seed L H (z+d) =
    Complex.exp (exponent d z/3)*seed L H z) (z : ℂ) (i : Fin N) :
    family L H N (z+d) i =
      Complex.exp (exponent d z/3) * Complex.exp (skew d (deltaY L H i)/3) * family L H N z i := by
  rw [family,family,add_right_comm z d, h,← mul_assoc,← mul_assoc,
    ← Complex.exp_add,← Complex.exp_add,← Complex.exp_add,skew,exponent,exponent]
  congr 2
  ring

theorem delta_skew (d : ℂ) (i : Fin N) :
    skew d (deltaY L H i) = ((i.val:ℂ)/N)*skew d (offset L H (0,1)) := by
  simpa [deltaY] using skew_smul d (offset L H (0,1)) ((i.val:ℝ)/N)

theorem family_diff (L H N : ℕ) [NeZero H] :
    Differentiable ℂ (family L H N) := by
  rw [differentiable_pi]
  intro i
  exact (((differentiable_const (-conj (deltaY L H i))).mul differentiable_id).div_const 3).cexp.mul
    ((seed_diff L H).comp (differentiable_id.add_const _))

theorem family_ne (L H : ℕ) [NeZero H] (i : Fin N) : family L H N (-deltaY L H i) i ≠ 0 := by
  rw [family, neg_add_cancel]
  exact mul_ne_zero (Complex.exp_ne_zero _) (seed_zero L H)

theorem substep_skew (L H : ℕ) [NeZero H] :
    skew (stepX H) (offset L H (0,1)) = 6*π*Complex.I := by
  rw [skew_eq,Complex.conj_ofReal, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul,add_zero,subcell_area]
  push_cast
  ring

theorem family_substep (L H : ℕ) [NeZero H] (z : ℂ) (i : Fin N) :
    family L H N (z+stepX H) i =
      Complex.exp (exponent (stepX H) z/3) * root i * family L H N z i := by
  have hs (w) : seed L H (w+stepX H) =
      Complex.exp (exponent (stepX H) w/3)*seed L H w := by
    simpa using seed_horizontal L H w 1
  rw [shift_family hs,delta_skew,substep_skew,root]
  congr 3
  ring

theorem family_third [NeZero H] (hm : L*H = 3*N) : ThirdRow L H (family L H N) := by
  refine ⟨family_diff L H N,?_,?_⟩
  · have hs (w) : seed L H (w+offset L H (1,0)) =
        Complex.exp (exponent (offset L H (1,0)) w/3)*seed L H w := by
      rw [first_subcell L H hm,seed_horizontal]
    intro z
    funext i
    rw [Pi.smul_apply,smul_eq_mul,shift_family hs,delta_skew,skew_offset,
      show wedge (1,0) (0,1) = 1 by decide, Int.cast_one, one_mul,
      show (L:ℂ)*H = 3*N by exact_mod_cast hm]
    have he : Complex.exp ((i.val:ℂ)/N*(2*π*Complex.I*(3*N))/3) = 1 := by
      rw [← root_order i,root,← Complex.exp_nat_mul]
      congr 1
      ring
    rw [he,mul_one]
  · intro z
    funext i
    rw [Pi.smul_apply,smul_eq_mul,shift_family (seed_vertical L H),delta_skew,skew_offset,
      show wedge (0,1) (0,1) = 0 by decide]
    simp

end FCI.Box
