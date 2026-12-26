module

public import FCI.Bose.Kinetic
public import FCI.PhysicalKernel

/-!
# Physical charge sectors, conservation and the chemical shift
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose
open Fock

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem lower_charge (i : ι) (ψ : State ι) :
    lower i (charge ι ψ) = charge ι (lower i ψ) + lower i ψ := by
  apply PiLp.ext
  intro s
  rw [PiLp.add_apply,charge_at]
  by_cases h : i ∈ s
  · simp [lower_at,h]
  simp [lower_at,h,charge_at,card_insert_of_notMem h,add_mul]

theorem charge_raise (i : ι) (ψ : State ι) :
    charge ι (raise i ψ) = raise i (charge ι ψ) + raise i ψ := by
  apply PiLp.ext
  intro s
  rw [PiLp.add_apply,charge_at]
  by_cases h : i ∈ s
  · have hc : s.card = (s.erase i).card + 1 := by
      rw [← card_insert_of_notMem (notMem_erase i s),insert_erase h]
    simp only [raise_at,h,ite_true,charge_at]
    conv_lhs => rw [hc]
    simp [add_mul]
  simp [raise_at,h]

theorem charge_hop (A : Matrix ι ι ℂ) (ψ : State ι) :
    charge ι (hop A ψ) = hop A (charge ι ψ) := by
  simp only [hop,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,
    map_sum,map_smul,lower_charge,charge_raise,map_add]

theorem spin_conserves {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (μ : ℝ) (N : ℕ) : Conserves (spinHamiltonian A μ N) := by
  intro ψ
  simp only [spinHamiltonian,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,
    map_sub,map_smul,charge_hop]

theorem spin_fixed {n : ℕ} {ψ : State ι} (hn : Sector n ψ) (A : Matrix ι ι ℂ) (μ : ℝ) :
    spinHamiltonian A μ n ψ = hop A ψ := by
  simp [spinHamiltonian,hn.charge_eq]

open Matrix

theorem spin_adj {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (μ : ℝ) (N : ℕ) :
    LinearMap.adjoint (spinHamiltonian A μ N) = spinHamiltonian A μ N := by
  simp only [spinHamiltonian,← one_charge,map_sub,map_smulₛₗ,hop_adj,hA.eq,
    conjTranspose_one,Complex.conj_ofReal,Complex.conj_natCast,LinearMap.adjoint_id]

end FCI.Bose
