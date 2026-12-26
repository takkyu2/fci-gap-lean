module

public import FCI.Bose.Spin.Narrow
public import FCI.Bose.Short.Log

/-!
# Lowest two eigenstates and their orthogonal projector
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Box Level Berry Fock Matrix
open scoped ContDiff

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {A : Module.End ℂ E} {c η δ : ℝ}

theorem PairLevels.edges (h : PairLevels A c η δ) (ha : A.IsSymmetric)
    (i : Fin (finrank ℂ E)) :
    (i.rev.val < 2 → ha.eigenvalues rfl i ∈ Set.Icc (c-η) (c+η)) ∧
    (2 ≤ i.rev.val → c+δ ≤ ha.eigenvalues rfl i) := by
  obtain ⟨_,hd,hl,hu,ho,_⟩ := h
  let e := fun i : Fin (finrank ℂ E) => ha.eigenvalues rfl i.rev
  have hm : Monotone e := fun _ _ h => ha.eigenvalues_antitone rfl (Fin.rev_le_rev.mpr h)
  rw [← show e i.rev = ha.eigenvalues rfl i by simp [e]]
  refine ⟨fun hi => ⟨?_,?_⟩,fun hi => ?_⟩
  · exact le_trans (show c-η ≤ e ⟨0,by omega⟩ from hl) (hm (Nat.zero_le _))
  · exact (hm (show i.rev ≤ (⟨1,by omega⟩ : Fin (finrank ℂ E)) from
      show i.rev.val ≤ 1 by omega)).trans hu
  · exact le_trans (show c+δ ≤ e ⟨2,hd⟩ from ho) (hm hi)

theorem PairLevels.bottom (h : PairLevels A c η δ) (ha : A.IsSymmetric)
    (v : E) : (c-η)*‖v‖^2 ≤ form A v := by
  obtain ⟨_,hd,hl,_⟩ := h
  let b := ha.eigenvectorBasis rfl
  rw [expansion ha rfl,← b.repr.norm_map v,PiLp.norm_sq_eq_of_L2,mul_sum]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact le_trans (show c-η ≤ ha.eigenvalues rfl (⟨0,by omega⟩ : Fin (finrank ℂ E)).rev
    from hl) (ha.eigenvalues_antitone rfl (by simp [Fin.le_def,Fin.val_rev]; omega))
end

section
variable {L H N : ℕ} {A B : Module.End ℂ (Space L H)}
    {P Q : Matrix (Config L H) (Config L H) ℂ} {a c d δ η : ℝ}
    {K J : Operators L H} {T U : Family L H}


structure Lowest (A : Module.End ℂ (Space L H)) (P : Matrix (Config L H) (Config L H) ℂ) : Prop where
  symm : A.IsSymmetric
  action : ∀ i : Ix L H,
    let b := symm.eigenvectorBasis rfl
    P.toEuclideanLin (b i) = if i.rev.val < 2 then b i else 0

namespace Lowest
theorem diagonal (h : Lowest A P) (ha : A.IsSymmetric) :
    inBasis (ha.eigenvectorBasis rfl) P = Matrix.diagonal Short.filledTwo := by
  apply inBasis_diag
  intro i
  rw [h.action i,Short.filledTwo]
  split <;> simp

theorem unique (h : Lowest A P) (h' : Lowest A Q) : P = Q :=
  (inBasis (h.symm.eigenvectorBasis rfl)).injective
    ((h.diagonal h.symm).trans (h'.diagonal h.symm).symm)

theorem repr (h : Lowest A P) (v : Space L H) (i : Ix L H) :
    let b := h.symm.eigenvectorBasis rfl
    b.repr (P.toEuclideanLin v) i = if i.rev.val < 2 then b.repr v i else 0 := by
  let b := h.symm.eigenvectorBasis rfl
  let Q := P.toEuclideanLin
  let f := (EuclideanSpace.proj i).toLinearMap.comp b.repr.toLinearEquiv.toLinearMap
  have he : f.comp Q = if i.rev.val < 2 then f else 0 := by
    apply b.toBasis.ext
    intro j
    change f (Q (b j)) = (if i.rev.val < 2 then f else 0) (b j)
    rw [show Q (b j) = if j.rev.val < 2 then b j else 0 from h.action j]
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

theorem upper (h : Lowest A P) (he : PairLevels A c η δ) {v : Space L H}
    (hv : P.toEuclideanLin v = v) : form A v ≤ (c+η)*‖v‖^2 := by
  let b := h.symm.eigenvectorBasis rfl
  rw [expansion h.symm rfl,← b.repr.norm_map v,PiLp.norm_sq_eq_of_L2,mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : i.rev.val < 2
  · exact mul_le_mul_of_nonneg_right (((he.edges _ i).1 hi).2) (sq_nonneg _)
  · have hh := h.repr v i
    dsimp only at hh
    rw [hv,ite_eq_right hi] at hh
    rw [hh,norm_zero,zero_pow (by decide),mul_zero,mul_zero]

theorem outside (h : Lowest A P) (he : PairLevels A c η δ) {v : Space L H}
    (hv : P.toEuclideanLin v = 0) : (c+δ)*‖v‖^2 ≤ form A v := by
  let b := h.symm.eigenvectorBasis rfl
  rw [expansion h.symm rfl,← b.repr.norm_map v,PiLp.norm_sq_eq_of_L2,mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : i.rev.val < 2
  · have hh := h.repr v i
    dsimp only at hh
    rw [hv,map_zero,ite_eq_left hi] at hh
    rw [← hh]
    simp
  · exact mul_le_mul_of_nonneg_right ((he.edges _ i).2 (le_of_not_gt hi)) (sq_nonneg _)

end Lowest
end

end FCI.Bose.Spin
