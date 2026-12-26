module

public import FCI.CrossMatrix
public import FCI.Cert.All

/-!
# Using the restricted integer form on real tests of complex vectors

Only the span of the finitely many tested columns is needed. The ambient
Hilbert space may be infinite dimensional.
-/

@[expose] public section
noncomputable section
open Finset Real
open scoped InnerProductSpace
namespace FCI.Cert
open Hol

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {d : ℕ}

def Supported (d : ℕ) (w : ℕ → E) :=
  ∀ z : E, ∃ f ∈ space d, ∀ h ∈ range (dim d), ip z (w h) = f h

theorem support_test (h : nonnegative d) {w : ℕ → E} (hw : Supported d w) (z : E) :
    0 ≤ ∑ i ∈ range (dim d), ∑ j ∈ range (dim d), (four rows d i j:ℝ) *
      ip z (w i) * ip z (w j) := by
  obtain ⟨f,hf,he⟩ := hw z
  refine (h _ hf).trans_eq ?_
  exact sum_congr rfl fun i hi => sum_congr rfl fun j hj => by rw [he i hi,he j hj]

theorem support_form (h : nonnegative d) {w : ℕ → E} (hw : Supported d w) :
    0 ≤ ∑ i ∈ range (dim d), ∑ j ∈ range (dim d),
      (four rows d i j:ℝ) * ip (w i) (w j) := by
  let _ := InnerProductSpace.rclikeToReal ℂ E
  let W := Submodule.span ℝ (Set.range (fun i : Fin (dim d) => w i.val))
  let _ : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite _ (Set.finite_range _)
  let b := stdOrthonormalBasis ℝ W
  have he (i j : ℕ) (hi : i ∈ range (dim d)) (hj : j ∈ range (dim d)) :
      ip (w i) (w j) = ∑ k, ip (b k : E) (w i) * ip (b k : E) (w j) := by
    let x : W := ⟨w i,Submodule.subset_span ⟨⟨i,mem_range.mp hi⟩,rfl⟩⟩
    let y : W := ⟨w j,Submodule.subset_span ⟨⟨j,mem_range.mp hj⟩,rfl⟩⟩
    have hv (x y : W) : ⟪x,y⟫_ℝ = ip (x:E) (y:E) := by
      rw [W.coe_inner,real_inner_eq_re_inner ℂ]
      rfl
    refine (hv x y).symm.trans ((b.sum_inner_mul_inner x y).symm.trans ?_)
    exact sum_congr rfl fun k _ => by rw [real_inner_comm (b k) x,hv,hv]
  refine (sum_nonneg (s := univ) fun k _ => support_test h hw (b k : E)).trans_eq ?_
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [he i j hi hj,mul_sum]
  simp only [mul_assoc]

end FCI.Cert
