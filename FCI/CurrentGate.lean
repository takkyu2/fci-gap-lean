module

public import FCI.SeamModel

/-!
# Only the local charges contribute to a local current commutator
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
namespace FCI.Box
open Cooling Fock Screen Flow Flow.Resolution
namespace Flux

variable {L H : ℕ} [NeZero L] [NeZero H] {r R ρ δ η m b M ε : ℝ}
    {A B C D K J U : EndC L H} {x y : Cell L H} {V : Submodule ℂ (Space L H)}
    {n : ℕ} {t : Twist}
variable {X Y P G : EndC L H} {d : Twist} {c s : ℝ}
variable {F Q : Field L H} {W : Cell L H → Field L H}

open _root_.FCI.Frame
open scoped Fin.CommRing ComplexConjugate
variable {z : Cell L H} {u v : Site}

variable {D₀ : ℝ} {Y₁ Y₂ : Terms L H}


open Berry
variable {κ a ℓ ν : ℝ} {S : Family L H} {E : Operators L H} {N R₀ : ℕ} {hr : 0 < r}

open Radius
variable {D N₁ C : ℝ}

omit [NeZero L] [NeZero H] in
theorem occ_evaluate (i : Orb (Cell L H)) (v : Space L H) (s : Config L H) :
    bilinear i i v s = if i ∈ s then v s else 0 := occ_at i v s

def gatePart (x : Cell L H) (d : Twist) (i : Orb (Cell L H)) :=
  -((angle x i.1 d:ℂ)*Complex.I) • bilinear i i

omit [NeZero L] [NeZero H] in
theorem gate_sum (x : Cell L H) (d : Twist) : gate x d = ∑ i, gatePart x d i := by
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro s
  rw [gate,diag_apply,sum_apply]
  let f := EuclideanSpace.proj (𝕜 := ℂ) s
  change _ = f (∑ i, gatePart x d i v)
  have hf (u : Space L H) : f u = u s := rfl
  rw [map_sum]
  simp only [hf,gatePart,smul_apply,PiLp.smul_apply,smul_eq_mul,occ_evaluate,mul_ite,mul_zero,
    Fintype.sum_ite_mem,phaseSum,Complex.ofReal_sum,Finset.sum_mul,← Finset.sum_neg_distrib]

omit [NeZero L] [NeZero H] in
theorem gatePart_bound (hd : Axis d) (x : Cell L H) (i : Orb (Cell L H)) :
    ‖gatePart x d i‖ ≤ 1 := by
  rw [gatePart,norm_smul,norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_I,mul_one]
  exact (mul_le_of_le_one_right (abs_nonneg _) (bilinear_bound ..)).trans (axis_bound hd x _)

theorem commute_outside (ha : Disk x D A) {i : Orb (Cell L H)} (hi : i ∉ sites (inside x D))
    (d : Twist) : Commute (gatePart x d i) A := by
  have hx : i.1 ∉ inside x D := fun h => hi (mem_product.mpr ⟨h,mem_univ _⟩)
  have ht : Supported (sites {i.1}) 0 (bilinear i i) :=
    bilinear_support (mem_singleton_self _) (mem_singleton_self _) i.2 i.2
  exact Commute.smul_left (Supported.commute ht ha
    (sites_disjoint (disjoint_singleton_left.mpr hx))) _

theorem local_gate (ha : Disk x D A) (d : Twist) :
    bracket (gate x d) A = ∑ i ∈ sites (inside x D), bracket (gatePart x d i) A := by
  have hi : bracket (gate x d) A = ∑ i, bracket (gatePart x d i) A := by
    simp only [gate_sum,bracket,Finset.sum_mul,Finset.mul_sum,Finset.sum_sub_distrib]
  rw [hi]
  exact (sum_subset (subset_univ _) (fun i _ he => sub_eq_zero.mpr (commute_outside ha he d).eq)).symm

end Flux
end FCI.Box
