module

public import FCI.BottomProjector

/-!
# A smooth scalar reference for a split cluster, even at internal crossings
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


def mean (A : Module.End ℂ (Space L H)) (P : Matrix (Config L H) (Config L H) ℂ) :=
  (P * matrixOf A).trace.re / P.trace.re

def occupiedSet (L H : ℕ) : Finset (Ix L H) := univ.filter (fun i => i.rev.val < 3)

theorem Lowest.trace (h : Lowest A P) :
    P.trace.re = ((occupiedSet L H).card:ℝ) := by
  rw [← inBasis_trace (h.symm.eigenvectorBasis rfl),h.diagonal h.symm,
    Matrix.trace,Complex.re_sum]
  simp [Matrix.diag_apply,Berry.occupied,apply_ite Complex.re,occupiedSet]

theorem Lowest.positive (h : Lowest A P) (he : Levels A c η δ) : 0 < P.trace.re := by
  obtain ⟨_,hd,_⟩ := he
  rw [h.trace]
  apply Nat.cast_pos.mpr
  exact card_pos.mpr ⟨(⟨0,by omega⟩ : Ix L H).rev,mem_filter.mpr
    ⟨mem_univ _,by rw [Fin.rev_rev]; exact Nat.zero_lt_succ 2⟩⟩

theorem Lowest.sum (h : Lowest A P) :
    (P * matrixOf A).trace.re = ∑ i ∈ occupiedSet L H, h.symm.eigenvalues rfl i := by
  rw [← inBasis_trace (h.symm.eigenvectorBasis rfl),inBasis_mul,h.diagonal h.symm,
    Berry.levels (K := fun _ => A) 0 h.symm,Matrix.trace,Complex.re_sum,occupiedSet,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply,diagonal_mul,Berry.occupied,diagonal_apply_eq]
  split <;> simp

theorem Lowest.mean_near (h : Lowest A P) (he : Levels A c η δ) :
    |mean A P - c| ≤ η := by
  have hp := h.positive he
  unfold mean
  rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ hp,div_le_iff₀ hp,
    h.trace,h.sum]
  have bounds (i) (hi : i ∈ occupiedSet L H) := (he.edges h.symm i).1 (mem_filter.mp hi).2
  constructor
  · simpa only [sum_const,nsmul_eq_mul,neg_add_eq_sub,mul_comm] using
      (sum_le_sum (s := occupiedSet L H) fun i hi => (bounds i hi).1)
  · simpa only [sum_const,nsmul_eq_mul,add_comm,mul_comm] using
      (sum_le_sum (s := occupiedSet L H) fun i hi => (bounds i hi).2)

theorem smooth_mean (hk : Smooth (fun t => matrixOf (K t))) (hp : Smooth T)
    (ht : ∀ t, 0 < (T t).trace.re) : ContDiff ℝ ∞ (fun t => mean (K t) (T t)) :=
  (Complex.reCLM.contDiff.comp (hp.mul hk).tr).div
    (Complex.reCLM.contDiff.comp hp.tr) (fun t => (ht t).ne')

end SpectralBand
end FCI.Box
