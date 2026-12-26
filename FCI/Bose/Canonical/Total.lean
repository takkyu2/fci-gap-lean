module

public import FCI.Bose.Canonical.Number
public import FCI.Bose.Canonical.Intertwine
public import FCI.Bose.Number

/-!
# The full number operator and its exact charge on the binary inclusion
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {K n : ℕ}
variable {v w : Ket ι K} {i j : ι} {s : Config ι K}
open Matrix Hol
variable {Q : Matrix ι ι ℂ}

abbrev particles (ι : Type*) [Fintype ι] [DecidableEq ι] (K : ℕ) :=
  number K (1 : Matrix ι ι ℂ)

theorem id_row (K : ℕ) (i : ι) : mode K ((1 : Matrix ι ι ℂ) i) = down K i := by
  simp [mode,Matrix.one_apply,ite_smul]

theorem particles_at (v : Ket ι K) (s : Config ι K) :
    particles ι K v s = (count s:ℂ) * v s := by
  change EuclideanSpace.proj s (particles ι K v) = _
  simp only [particles,number,id_row,adjoint_down,LinearMap.sum_apply,LinearMap.comp_apply,
    map_sum,count,Nat.cast_sum,sum_mul]
  exact sum_congr rfl fun i _ => up_down_at v s i

theorem id_proj : Fock.Projector (1 : Matrix ι ι ℂ) := ⟨conjTranspose_one,one_mul _⟩

theorem mode_total (hv : Below n v) (hk : n < K) (f : ι → ℂ) :
    mode K f (particles ι K v) = particles ι K (mode K f v) + mode K f v := by
  rw [particles,mode_number id_proj f hv hk,vecMul_one]

theorem pair_total (hv : Below n v) (hk : n < K) (f : ι → ℂ) :
    pair K f (particles ι K v) = particles ι K (pair K f v) + (2:ℂ) • pair K f v := by
  rw [pair_apply,mode_total hv hk,map_add,mode_total (hv.mode f) hk,pair_apply,map_smul,
    smul_add,smul_add,two_smul,add_assoc]

theorem charge_spin (K : ℕ) (ψ : Fock.State ι) :
    particles ι (K+2) (includeSpin K ψ) = includeSpin K (Fock.charge ι ψ) := by
  apply PiLp.ext
  intro s
  rw [particles_at]
  by_cases h : binary s
  · rw [spin_val _ h,spin_val _ h,Fock.charge_at]
    have he : count s = (occupied s).card := by
      rw [occupied,card_filter,count]
      apply sum_congr rfl
      intro i _
      have hi := h i
      split <;> omega
    rw [he]
  · rw [spin_zero _ h,spin_zero _ h,mul_zero]

end FCI.Bose.Canonical
