module

public import FCI.BandModel
public import FCI.Split

/-!
# Occupation basis and instantaneous spectral coordinates
-/

@[expose] public section
noncomputable section
open Matrix Module
open scoped ComplexConjugate
namespace FCI.Berry
open Box Level

variable {U : Type} [Fintype U] [DecidableEq U] {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ U))

theorem inBasis_apply (A : Matrix U U ℂ) (i j : Fin n) :
    inBasis b A i j = b.repr (A.toEuclideanLin (b j)) i := by
  rw [inBasis,LinearEquiv.trans_apply,LinearMap.toMatrix_apply,b.coe_toBasis_repr_apply,
    b.coe_toBasis]

theorem inBasis_mul (A B : Matrix U U ℂ) :
    inBasis b (A*B) = inBasis b A * inBasis b B := by
  have hc : (A*B).toEuclideanLin = A.toEuclideanLin.comp B.toEuclideanLin :=
    Matrix.toLpLin_mul 2 2 2 _ _
  simp only [inBasis,LinearEquiv.trans_apply,hc,LinearMap.toMatrix_comp b.toBasis b.toBasis]

theorem inBasis_adj (A : Matrix U U ℂ) :
    inBasis b Aᴴ = (inBasis b A)ᴴ := by
  rw [inBasis,LinearEquiv.trans_apply,LinearEquiv.trans_apply,
    toEuclideanLin_conjTranspose_eq_adjoint,LinearMap.toMatrix_adjoint]

theorem inBasis_trace (A : Matrix U U ℂ) :
    (inBasis b A).trace = A.trace := by
  rw [inBasis,LinearEquiv.trans_apply,← LinearMap.trace_eq_matrix_trace,
    LinearMap.trace_eq_matrix_trace ℂ (PiLp.basisFun 2 ℂ U)]
  change (LinearMap.toMatrix _ _ (toLpLin 2 2 A)).trace = _
  rw [toLpLin_eq_toLin,LinearMap.toMatrix_toLin]

theorem inBasis_diag {e : Fin n → ℂ} {A : Matrix U U ℂ}
    (h : ∀ j, A.toEuclideanLin (b j) = e j • b j) :
    inBasis b A = diagonal e := by
  ext i j : 1
  rw [inBasis_apply,h,map_smul,b.repr_self,PiLp.smul_apply,PiLp.single_apply,diagonal_apply]
  split <;> simp_all

variable {L H N : ℕ} {K : Operators L H} {P : Family L H} {δ : ℝ}

theorem levels (t : Twist) (ha : (K t).IsSymmetric) :
    inBasis (ha.eigenvectorBasis rfl) (matrixOf (K t)) =
      diagonal (fun i => (ha.eigenvalues rfl i : ℂ)) := by
  apply inBasis_diag
  intro i
  rw [matrixOf,LinearEquiv.apply_symm_apply,ha.apply_eigenvectorBasis]
  rfl

theorem onBand (h : SplitTriple N K P δ) (hd : 0 < δ) (t : Twist) (ha : (K t).IsSymmetric) :
    inBasis (ha.eigenvectorBasis rfl) (P t) = diagonal occupied := by
  obtain ⟨_,_,_,_,he,_,_,_,hc,_⟩ := h.2.2 t
  have hw : Window ha (δ/2) := (hc.window hd).choose_spec
  apply inBasis_diag
  intro i
  have hh := he _ (ha.eigenvalues rfl i) (ha.apply_eigenvectorBasis rfl i)
    ((ha.eigenvectorBasis rfl).orthonormal.ne_zero i)
  rw [occupied]
  split
  next hi =>
    rw [ite_eq_left ((hw i).1 hi)] at hh
    rw [one_smul]
    exact PiLp.ext (congrFun hh)
  next hi =>
    rw [ite_eq_right (not_lt.mpr (((hw i).2 (le_of_not_gt hi)).le.trans (le_abs_self _)))] at hh
    rw [zero_smul]
    exact PiLp.ext (congrFun hh)

theorem commutation (h : SplitTriple N K P δ) (hd : 0 < δ) (t : Twist) :
    matrixOf (K t) * P t = P t * matrixOf (K t) := by
  obtain ⟨_,_,_,_,_,_,_,_,⟨ha,_⟩,_⟩ := h.2.2 t
  apply (inBasis (ha.eigenvectorBasis rfl)).injective
  rw [inBasis_mul,inBasis_mul,levels t ha,onBand h hd t ha,
    diagonal_mul_diagonal,diagonal_mul_diagonal]
  simp only [mul_comm]

end FCI.Berry
