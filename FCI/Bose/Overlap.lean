module

public import FCI.Bose.Gram

/-!
# Hermiticity and cancellation of the two physical diagonal phases
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose
open Fock

open _root_.FCI.Frame
variable {L H : ℕ} {x y : ℝ} {z w u : ℂ} {i j : Site} {α β : Fin 2}

open Matrix

theorem overlap_conj (u v s : ℂ) : conj (overlap v u (-s)) = overlap u v s := by
  rw [overlap,overlap,← Complex.exp_conj]
  congr 1
  simp only [expo,norm_neg,map_add,map_div₀,map_mul,map_sub,map_neg,map_zero,starRingEnd_self_apply,
    Complex.conj_ofReal,map_ofNat]
  ring

theorem gram_hermitian (x y : ℝ) : (gram x y).IsHermitian := by
  apply Matrix.ext
  intro α β
  rw [conjTranspose_apply,← starRingEnd_apply,← (gram_sum β α x y).tsum_eq,
    ← (gram_sum α β x y).tsum_eq,← tsum_comp_neg (entry β α x y), Complex.conj_tsum]
  apply tsum_congr
  intro i
  simp only [entry,map_div₀,map_mul,phase_conj,pos_neg,overlap_conj,map_ofNat]

theorem overlap_diag (u s : ℂ) :
    overlap u u s = Complex.exp (-((‖s‖^2:ℝ):ℂ)/4) *
      Complex.exp (-((conj u*s).im:ℂ)*Complex.I) := by
  rw [overlap,← Complex.exp_add]
  congr 1
  have hh : 2*((conj u*s).im:ℂ)*Complex.I = conj u*s-conj s*u := by
    apply Complex.ext <;> simp [Complex.mul_im,Complex.mul_re] <;> ring
  unfold expo
  push_cast
  linear_combination hh/2 + (Complex.conj_mul' u)/2

theorem subsite_phase (α : Fin 2) (i : Site) :
    (conj (subsite α)*pos i).im = π * ((α.val:ℝ)*i.2) := by
  rw [subsite,pos,symplectic]
  simp [point,wide,wedge]

theorem parity_phase (n : ℤ) :
    Complex.exp (-((π * n:ℝ):ℂ)*Complex.I) = (-1:ℂ)^n := by
  rw [← Complex.exp_pi_mul_I,← Complex.exp_int_mul]
  push_cast
  rw [show -((π:ℂ)*n)*Complex.I = -(n * ((π:ℂ)*Complex.I)) by ring,Complex.exp_neg]
  rw [Complex.exp_int_mul,Complex.exp_pi_mul_I,← _root_.inv_zpow,inv_neg_one]

end FCI.Bose
