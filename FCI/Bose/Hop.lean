module

public import FCI.Bose.Spin
public import FCI.OneBody

/-!
# Hard-core second quantisation and the physical charge
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose
open Fock

open Matrix
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def row (v : ι → ℂ) : Op ι := ∑ i, v i • lower i

@[simp] theorem lower_adj (i : ι) : LinearMap.adjoint (lower i) = raise i := by
  apply LinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  rw [LinearMap.adjoint_inner_right, lower_inner]

@[simp] theorem raise_adj (i : ι) : LinearMap.adjoint (raise i) = lower i := by
  rw [← lower_adj, LinearMap.adjoint_adjoint]

theorem row_apply (v : ι → ℂ) (ψ : State ι) :
    row v ψ = ∑ i, v i • lower i ψ := by
  simp [row, LinearMap.sum_apply]

theorem row_comm (v w : ι → ℂ) (ψ : State ι) :
    row v (row w ψ) = row w (row v ψ) := by
  simp only [row_apply, map_sum, map_smul, smul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [lower_lower,smul_comm]

theorem row_lower (i : ι) (v : ι → ℂ) (ψ : State ι) :
    row v (lower i ψ) = lower i (row v ψ) := by
  simp only [row_apply, map_sum, map_smul, lower_lower i]

theorem row_mul (A B : Matrix ι ι ℂ) (i : ι) (ψ : State ι) :
    row ((A*B) i) ψ = ∑ j, A i j • row (B j) ψ := by
  simp only [row_apply, Matrix.mul_apply, sum_smul, smul_sum, mul_smul]
  rw [sum_comm]

theorem hop_rows (A : Matrix ι ι ℂ) (ψ : State ι) :
    hop A ψ = ∑ i, raise i (row (A i) ψ) := by
  simp only [hop, row_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    map_sum, map_smul]

theorem hop_mul_zero {A B : Matrix ι ι ℂ} {ψ : State ι} (hab : A*B = A) (hb : ∀ i, row (B i) ψ = 0) :
    hop A ψ = 0 := by
  rw [← hab, hop_rows]
  simp [row_mul,hb]

theorem one_charge : hop (1 : Matrix ι ι ℂ) = charge ι := by
  ext ψ
  simp [hop_rows,row_apply,Matrix.one_apply,ite_smul,raise_lower,charge,dΓ,
    LinearMap.sum_apply,occ]

theorem hop_expect (A : Matrix ι ι ℂ) (ψ : State ι) :
    ⟪ψ, hop A ψ⟫_ℂ = ∑ i, ∑ j, A i j * ⟪lower i ψ, lower j ψ⟫_ℂ := by
  simp only [hop, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    inner_sum, inner_smul_right, ← lower_inner]

theorem hop_adj (A : Matrix ι ι ℂ) : LinearMap.adjoint (hop A) = hop Aᴴ := by
  simp only [hop, map_sum, map_smulₛₗ, LinearMap.adjoint_comp, lower_adj, raise_adj,
    conjTranspose_apply, starRingEnd_apply]
  rw [sum_comm]

end FCI.Bose
