module

public import FCI.LindbladTerm

/-!
# Finite expansions of jump operators into labelled pieces
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.Cooling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem dissipator_sum {J : Type*} [Fintype J] (f : J → Obs E) :
    dissipator (∑ j, f j) (∑ j, f j) = ∑ j, ∑ k, dissipator (f j) (f k) := by
  apply ContinuousLinearMap.ext
  intro X
  simp only [sum_apply,dissipator_apply,star_sum,sum_mul,mul_sum,sum_sub_distrib,
    sum_add_distrib,← smul_sum]
  congr 1
  · exact sum_comm
  · congr 2 <;> exact sum_comm

theorem Pulse.expand (p : Pulse E) :
    p.gen = ∑ j, (p.a j:ℂ) • dissipator (p.op j) (p.op j) := by
  apply ContinuousLinearMap.ext
  intro X
  simp only [Pulse.gen_apply,Pulse.rate,Pulse.gain,sum_apply,smul_apply,pull_apply,mul_one,
    sum_mul,mul_sum,smul_mul_assoc,mul_smul_comm,dissipator_apply,smul_sub,smul_add,
    sum_sub_distrib,sum_add_distrib,smul_sum]
  simp only [smul_comm ((1/2:ℝ):ℂ) (↑_:ℂ)]

structure Pieces (p : Pulse E) where
  J : p.I → Type
  finite : ∀ i, Fintype (J i)
  op : ∀ i, J i → Obs E
  total : ∀ i, (∑ j, op i j) = p.op i

attribute [instance] Pieces.finite

theorem op_scale {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] (a : ℂ) (B : Obs Y) :
    ‖a • B‖ = ‖a‖ * ‖B‖ := norm_smul a B

namespace Pieces
variable {p : Pulse E} (b : Pieces p)

abbrev Index := Σ i : p.I, b.J i × b.J i

def increment (u : b.Index) : Channel E :=
  (p.a u.1:ℂ) • dissipator (b.op u.1 u.2.1) (b.op u.1 u.2.2)

theorem total_gen : p.gen = ∑ u, b.increment u := by
  rw [p.expand]
  simp only [Index,Fintype.sum_sigma,Fintype.sum_prod_type,increment,← smul_sum,
    ← dissipator_sum,b.total]

theorem norm_increment (u : b.Index) :
    ‖b.increment u‖ ≤ p.a u.1 * (2*‖b.op u.1 u.2.1‖*‖b.op u.1 u.2.2‖) := by
  rw [increment,op_scale (Y := Obs E),Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (p.pos _)]
  exact mul_le_mul_of_nonneg_left (dissipator_bound _ _) (p.pos _)

end Pieces
end FCI.Cooling
