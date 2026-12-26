module

public import FCI.Thermal

/-!
# Overlap of the two eigenbases under a single update
-/

@[expose] public section
noncomputable section
open Finset Module Real
open scoped InnerProductSpace
namespace FCI.Signal
open Cooling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {A B C : Obs E}

def overlap (h : Symmetric A) (k : Symmetric C) (f : ℝ → ℝ → ℝ) :=
  ∑ i, ∑ j, f (level h i) (level k j) * ‖(basis k).repr (basis h i) j‖^2

theorem overlap_rev (h : Symmetric A) (k : Symmetric C) (f : ℝ → ℝ → ℝ) :
    overlap k h f = overlap h k (fun x y => f y x) := by
  rw [overlap,overlap,sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [OrthonormalBasis.repr_apply_apply,OrthonormalBasis.repr_apply_apply,norm_inner_symm]

theorem overlap_mono (h : Symmetric A) (k : Symmetric C) {f g : ℝ → ℝ → ℝ}
    (he : ∀ x y, f x y ≤ g x y) : overlap h k f ≤ overlap h k g :=
  sum_le_sum fun _ _ => sum_le_sum fun _ _ => mul_le_mul_of_nonneg_right (he ..) (sq_nonneg _)

theorem overlap_sub (h : Symmetric A) (k : Symmetric C) (f g : ℝ → ℝ → ℝ) :
    overlap h k f - overlap h k g = overlap h k (fun x y => f x y - g x y) := by
  simp only [overlap,sub_mul,sum_sub_distrib]

theorem overlap_add (h : Symmetric A) (k : Symmetric C) (f g : ℝ → ℝ → ℝ) :
    overlap h k f + overlap h k g = overlap h k (fun x y => f x y + g x y) := by
  simp only [overlap,add_mul,sum_add_distrib]

theorem part_joint (h : Symmetric A) (k : Symmetric C) :
    part h = overlap h k (fun x _ => exp x) := by
  simp only [overlap,← mul_sum,weights,(basis h).orthonormal.1,one_pow,mul_one,part]

theorem price_joint (h : Symmetric A) (k : Symmetric C) :
    price h (A-C) = overlap h k (fun x y => exp x * (x-y)) := by
  rw [price,overlap]
  refine sum_congr rfl fun i _ => ?_
  have he : Cooling.val A (basis h i) = level h i := by
    rw [Cooling.val,eigen,inner_smul_right,Complex.re_ofReal_mul]
    change _ * RCLike.re (⟪basis h i,basis h i⟫_ℂ) = _
    rw [← InnerProductSpace.norm_sq_eq_re_inner,(basis h).orthonormal.1,one_pow,mul_one]
  simp only [val_sub,he,expansion k,mul_assoc,← mul_sum,sub_mul,sum_sub_distrib,
    weights,(basis h).orthonormal.1,one_pow,mul_one]

def spread (h : Symmetric A) (B : Obs E) := ∑ i, exp (level h i) * ‖B (basis h i)‖^2

theorem spread_joint (h : Symmetric A) (k : Symmetric C) :
    spread h (A-C) = overlap h k (fun x y => exp x * (x-y)^2) := by
  rw [spread,overlap]
  refine sum_congr rfl fun i _ => ?_
  rw [← weights k,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have he : (basis k).repr (C (basis h i)) j =
    (level k j:ℂ) * (basis k).repr (basis h i) j :=
    k.eigenvectorBasis_apply_self_apply rfl _ j
  rw [sub_apply,eigen,map_sub,map_smul,PiLp.sub_apply,PiLp.smul_apply,he,smul_eq_mul,
    ← sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,sq_abs,mul_assoc]

end FCI.Signal
