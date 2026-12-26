module

public import FCI.ThirdBasis
public import Mathlib.LinearAlgebra.Vandermonde

/-!
# Exact triplet in the physical unprojected parent

A translated determinant is tested on horizontal substeps. This gives a
Vandermonde determinant with nonzero row and column factors. Cubing, then
lifting through the physical interpolation map, gives a nonzero state.
-/

@[expose] public section
noncomputable section
open Finset Filter Module
namespace FCI.Box
open _root_.FCI.Frame
variable {L H N : ℕ}

theorem common_point {F : ℂ → Fin N → ℂ} (hF : Differentiable ℂ F)
    (hn : ∀ i, ∃ z, F z i ≠ 0) (s : Finset (Fin N)) : ∃ z, ∀ i ∈ s, F z i ≠ 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨c,hc⟩ := ih
    rw [differentiable_pi] at hF
    have ho : ∀ᶠ z in nhds c, ∀ j ∈ s, F z j ≠ 0 := by
      exact (eventually_all_finset s).mpr fun j hj =>
        ((hF j).continuous.continuousAt).eventually_ne (hc j hj)
    by_contra he
    have ha : AnalyticOnNhd ℂ (fun z => F z i) Set.univ := fun z _ => (hF i).analyticAt z
    have hb : AnalyticOnNhd ℂ (fun _ : ℂ => (0:ℂ)) Set.univ := fun _ _ => analyticAt_const
    obtain ⟨w,hw⟩ := hn i
    apply hw
    refine congrFun (ha.eq_of_eventuallyEq hb (z₀ := c) ?_) w
    filter_upwards [ho] with z hz
    by_contra h0
    exact he ⟨z, by simpa [h0] using hz⟩

variable (L H N) [NeZero H]

def rowFactor (H : ℕ) (z : ℂ) (m : ℕ) :=
  ∏ j ∈ range m, Complex.exp (exponent (stepX H) (z+(j:ℂ)*stepX H)/3)

omit [NeZero H] in
theorem rowFactor_ne (z : ℂ) (m : ℕ) : rowFactor H z m ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => Complex.exp_ne_zero _

theorem family_iterate (z : ℂ) (i : Fin N) (m : ℕ) :
    family L H N (z+(m:ℂ)*stepX H) i = rowFactor H z m * (family L H N z i * root i ^ m) := by
  induction m with
  | zero => simp [rowFactor]
  | succ m ih =>
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,family_substep, ih,
      rowFactor, rowFactor,prod_range_succ,pow_succ]
    ring

abbrev determinant (N : ℕ) : Alt N (Fin N → ℂ) := Matrix.detRowAlternating

theorem determinant_ne : ∃ z, slater (determinant N) (family L H N) z ≠ 0 := by
  obtain ⟨w,hw⟩ := common_point (family_diff L H N) (fun i => ⟨_,family_ne L H i⟩) univ
  let z : Points N := fun j => w+(j.val:ℂ)*stepX H
  let V := (Matrix.vandermonde (@root N)).transpose
  let D : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun j i => family L H N w i * V j i
  let r : Fin N → ℂ := fun j => rowFactor H w j.val
  have hh : family L H N ∘ z = fun j i => r j * D j i := by
    funext j i
    exact family_iterate L H N w i j.val
  refine ⟨z,?_⟩
  rw [slater,hh]
  change (Matrix.of (fun j i => r j * D j i)).det ≠ 0
  rw [Matrix.det_mul_column]
  apply mul_ne_zero (prod_ne_zero_iff.mpr fun j _ => rowFactor_ne H w j.val)
  rw [show D = Matrix.of (fun j i => family L H N w i * V j i) from rfl,Matrix.det_mul_row]
  apply mul_ne_zero (prod_ne_zero_iff.mpr hw)
  unfold V
  rw [Matrix.det_transpose]
  exact Matrix.det_vandermonde_ne_zero_iff.mpr (root_injective N)

variable {L H N} [NeZero L]

theorem ground_three (hm : L*H = 3*N) (θ : Twist) : finrank ℂ (ground L H θ N) = 3 := by
  have ht := family_third hm
  obtain ⟨z,hz⟩ := determinant_ne L H N
  refine full_of_one hm (in_images (cube_admissible ht (determinant N))
    (cube_diagonal ht.entire _)) ?_ θ
  exact fun h => pow_ne_zero 3 hz (congrFun h z)

/-- Every twist and every chemical potential, in the specified charge sector.
No lower bound for a positive eigenvalue enters this proof. -/
theorem exact_triplet (hm : L*H = 3*N) (hs : 36 < L*H) (θ : Twist) (μ : ℝ) :
    finrank ℂ (canonicalKernel L H θ μ N) = 3 := by
  rw [canonical_eq hm hs,ground_three hm]

end FCI.Box
