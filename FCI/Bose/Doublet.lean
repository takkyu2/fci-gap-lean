module

public import FCI.Bose.QuarterBasis

/-!
# Exact doublet in the half-filled physical hard-core Hamiltonian
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose
open Fock
open _root_.FCI.Frame Box
variable {L H N : ℕ}

variable (L H N) [NeZero H]

def rowFactor (H : ℕ) (z : ℂ) (m : ℕ) :=
  ∏ j ∈ range m, Complex.exp (exponent (stepX H) (z+(j:ℂ)*stepX H)/4)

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

theorem ground_two (hm : L*H = 2*N) (θ : Twist) : finrank ℂ (ground L H θ N) = 2 := by
  have ht := family_quarter (show 2*L*H=4*N by rw [mul_assoc,hm]; omega)
  obtain ⟨z,hz⟩ := determinant_ne (2*L) H N
  refine full_of_one hm (in_images (square_admissible ht (determinant N))) ?_ θ
  exact fun h => pow_ne_zero 2 hz (congrFun h z)

/-- Physical, unprojected hard-core hopping.  The charge is fixed to half the
number of unit cells. No spectral gap or absence of other low states is assumed. -/
theorem exact_doublet (hm : L*H = 2*N) (hn : 3 ≤ N) (θ : Twist) (μ : ℝ) :
    finrank ℂ (canonicalKernel L H θ μ N) = 2 := by
  rw [canonical_eq hn,ground_two hm]

end FCI.Bose
