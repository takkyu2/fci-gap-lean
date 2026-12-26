module

public import FCI.WaveShift

/-!
# Physical evaluation rows and the two weighted samples that reconstruct them
-/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open Fock _root_.FCI.Frame Jets Harmonic

variable {L H : ℕ}

namespace Motion

open Matrix
variable (k : Twist) (u v z w : ℂ)

def beam (k : Twist) (j : Fin 2) (z : ℂ) :=
  (frameRad k:ℂ)⁻¹ * c j * theta j k.1 k.2 z

def read (k : Twist) (i : Fin 2) (f : ℂ → ℂ) :=
  (frameRad k:ℂ)⁻¹ * c i * (if i = 0 then f 0 else deriv f 0)

def proj (k : Twist) := P k.1 k.2
def rowAt (k : Twist) (z : ℂ) := fun i => beam k i z

theorem beam_section (j : Fin 2) : Section 1 1 k (beam k j) := by
  refine ⟨(entire j k.1 k.2).const_mul _,fun z p => ?_⟩
  rw [unit_offset,beam,beam,translate_theta,mono_factor,mul_left_comm]

theorem beam_gram :
    ∑ j, beam k j z * conj (beam k j w) = source k.1 k.2 w z := by
  rw [coherent_identity k]
  refine sum_congr rfl fun j _ => ?_
  simp only [beam,map_mul,map_inv₀,Complex.conj_ofReal,← frameRad_sq,← inv_pow]
  ring

theorem read_beam (i j : Fin 2) : read k i (beam k j) = proj k i j := by
  have he := ((theta_deriv j k.1 k.2 0).const_mul ((frameRad k:ℂ)⁻¹ * c j)).deriv
  change deriv (beam k j) 0 = _ at he
  rw [read,he,beam,proj,P,Matrix.smul_apply,smul_eq_mul,scaled,of_apply,G,of_apply,
    ← frameRad_sq,← inv_pow]
  split <;> ring

theorem read_expand {f : ℂ → ℂ} (hf : Section 1 1 k f) :
    (∑ i, beam k i z * read k i f) = f z := by
  refine Eq.trans ?_ (one_cell_value hf z).symm
  refine sum_congr rfl fun i _ => ?_
  rw [beam,read,← frameRad_sq,← inv_pow]
  ring

theorem read_sum {f : Fin 2 → ℂ → ℂ} (hf : ∀ j, Differentiable ℂ (f j))
    (a : Fin 2 → ℂ) (i : Fin 2) :
    read k i (fun z => ∑ j, f j z * a j) = ∑ j, read k i (f j) * a j := by
  have hd : HasDerivAt (fun z => ∑ j, f j z * a j) (∑ j, deriv (f j) 0 * a j) 0 :=
    HasDerivAt.fun_sum fun j _ => ((hf j 0).hasDerivAt.mul_const _)
  simp only [read,hd.deriv]
  split <;> simp only [*,mul_sum,mul_assoc]

theorem project : rowAt k z ᵥ* proj k = rowAt k z := by
  funext j
  simpa only [read_beam] using! read_expand k z (beam_section k j)

end Motion
end FCI.Box
