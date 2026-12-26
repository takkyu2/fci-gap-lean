module

public import FCI.SpectralEdges

/-!
# The lowest three states without a fixed zero of energy
-/

@[expose] public section
noncomputable section
open Real Module Matrix Finset Filter Topology
open scoped ContDiff
namespace FCI.Box
open Level Berry Fock
namespace SpectralBand

variable {L H N : ℕ} {A B : Module.End ℂ (Space L H)}
    {P Q : Matrix (Config L H) (Config L H) ℂ} {a c d δ η : ℝ}
    {K J : Operators L H} {T U : Family L H}


structure Lowest (A : Module.End ℂ (Space L H)) (P : Matrix (Config L H) (Config L H) ℂ) : Prop where
  symm : A.IsSymmetric
  action : ∀ i : Ix L H,
    let b := symm.eigenvectorBasis rfl
    P.toEuclideanLin (b i) = if i.rev.val < 3 then b i else 0

namespace Lowest
theorem diagonal (h : Lowest A P) (ha : A.IsSymmetric) :
    inBasis (ha.eigenvectorBasis rfl) P = Matrix.diagonal occupied := by
  apply inBasis_diag
  intro i
  rw [h.action i,Berry.occupied]
  split <;> simp

theorem unique (h : Lowest A P) (h' : Lowest A Q) : P = Q :=
  (inBasis (h.symm.eigenvectorBasis rfl)).injective
    ((h.diagonal h.symm).trans (h'.diagonal h.symm).symm)

theorem repr (h : Lowest A P) (v : Space L H) (i : Ix L H) :
    let b := h.symm.eigenvectorBasis rfl
    b.repr (P.toEuclideanLin v) i = if i.rev.val < 3 then b.repr v i else 0 := by
  let b := h.symm.eigenvectorBasis rfl
  let Q := P.toEuclideanLin
  let f := (EuclideanSpace.proj i).toLinearMap.comp b.repr.toLinearEquiv.toLinearMap
  have he : f.comp Q = if i.rev.val < 3 then f else 0 := by
    apply b.toBasis.ext
    intro j
    change f (Q (b j)) = (if i.rev.val < 3 then f else 0) (b j)
    rw [show Q (b j) = if j.rev.val < 3 then b j else 0 from h.action j]
    by_cases hij : i = j
    · subst j
      split <;> simp
    · have hz : f (b j) = 0 := by
        change b.repr (b j) i = 0
        rw [b.repr_self,PiLp.single_apply,ite_eq_right hij]
      split <;> split <;> simp [hz]
  change f.comp Q v = if _ then f v else 0
  rw [he]
  split <;> rfl

theorem upper (h : Lowest A P) (he : Levels A c η δ) {v : Space L H}
    (hv : P.toEuclideanLin v = v) : form A v ≤ (c+η)*‖v‖^2 := by
  let b := h.symm.eigenvectorBasis rfl
  rw [expansion h.symm rfl,← b.repr.norm_map v,PiLp.norm_sq_eq_of_L2,mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : i.rev.val < 3
  · exact mul_le_mul_of_nonneg_right (((he.edges _ i).1 hi).2) (sq_nonneg _)
  · have hh := h.repr v i
    dsimp only at hh
    rw [hv,ite_eq_right hi] at hh
    rw [hh,norm_zero,zero_pow (by decide),mul_zero,mul_zero]

theorem outside (h : Lowest A P) (he : Levels A c η δ) {v : Space L H}
    (hv : P.toEuclideanLin v = 0) : (c+δ)*‖v‖^2 ≤ form A v := by
  let b := h.symm.eigenvectorBasis rfl
  rw [expansion h.symm rfl,← b.repr.norm_map v,PiLp.norm_sq_eq_of_L2,mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : i.rev.val < 3
  · have hh := h.repr v i
    dsimp only at hh
    rw [hv,map_zero,ite_eq_left hi] at hh
    rw [← hh]
    simp
  · exact mul_le_mul_of_nonneg_right ((he.edges _ i).2 (le_of_not_gt hi)) (sq_nonneg _)

end Lowest

end SpectralBand
end FCI.Box
