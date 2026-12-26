module

public import FCI.Bose.Spin.Lowest

/-!
# Following the mean energy by small displacements of a doublet contour
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Box Level Berry Fock Matrix
open scoped ContDiff

section
variable {L H N : ℕ} {A B : Module.End ℂ (Space L H)}
    {P Q : Matrix (Config L H) (Config L H) ℂ} {a c d δ η : ℝ}
    {K J : Operators L H} {T U : Family L H}


open Flow

def offset (A : Module.End ℂ (Space L H)) (a : ℝ) : Module.End ℂ (Space L H) :=
  A - (a:ℂ) • 1

theorem offset_smooth (hk : Smooth (fun t => matrixOf (K t))) {f : Twist → ℝ}
    (hf : ContDiff ℝ ∞ f) :
    Smooth (fun t => matrixOf (offset (K t) (f t))) := by
  intro i j
  simp only [offset,matrixOf,map_sub,map_smul,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  exact (hk i j).sub ((Complex.ofRealCLM.contDiff.comp hf).mul contDiff_const)

/-- The comparison subspace need not be invariant under the Hamiltonian. -/
structure Slice (N : ℕ) (η δ : ℝ) (A : Module.End ℂ (Space L H)) (c : ℝ) : Prop where
  symm : A.IsSymmetric
  charge : Conserves A
  large : 2 < finrank ℂ (Space L H)
  bounds : ∃ V : Submodule ℂ (Space L H), V ≤ chargeSpace L H N ∧ finrank ℂ V = 2 ∧
    Band V (centered (boundedOp A) c) η δ

theorem slice (h : Island N η δ A) (hd : 2 < finrank ℂ (Space L H)) :
    ∃ c, Slice N η δ A c := by
  obtain ⟨c,hc⟩ := h.bounds
  exact ⟨c,h.self,h.charge,hd,hc⟩

namespace Slice

theorem levels (h : Slice N η δ A c) : PairLevels A c η δ := by
  obtain ⟨V,_,hr,hk⟩ := h.bounds
  refine pair_levels h.symm h.large hr (fun v => ?_) (fun v hv => ?_) (fun v hv => ?_)
  · have he := hk.lower v
    rw [centered_val] at he
    change _ ≤ Cooling.val (boundedOp A) v
    linarith only [he]
  · have he := hk.upper v hv
    rw [centered_val] at he
    change Cooling.val (boundedOp A) v ≤ _
    linarith only [he]
  · have he := hk.outside v hv
    rw [centered_val] at he
    change _ ≤ Cooling.val (boundedOp A) v
    linarith only [he]

theorem window (h : Slice N η δ A c) (hd : 0 < δ) (he : η ≤ δ/128)
    (hc : |c-a| ≤ δ/16) : ∃ ha : (offset A a).IsSymmetric, Short.PairWindow ha (δ/2) := by
  obtain ⟨V,_,hr,hk⟩ := h.bounds
  have hb := (hk.shift hc (D := 3*δ/4+δ/8) (by linarith)).relax
    (show η+δ/16 ≤ δ/8 by linarith) le_rfl
  exact Short.pair_window
    (Bose.cluster_of_bounds (to_symm hb.self) h.large hr hb.lower hb.upper hb.outside) hd

theorem lowest (h : Slice N η δ A c) (hd : 0 < δ) (he : η ≤ δ/128)
    (hc : |c-a| ≤ δ/16) :
    Lowest A (contour (δ/2) (matrixOf (offset A a))) := by
  obtain ⟨hs,hw⟩ := h.window hd he hc
  refine ⟨h.symm,fun i => ?_⟩
  let b := h.symm.eigenvectorBasis rfl
  let e := h.symm.eigenvalues rfl i
  have hv : offset A a (b i) = ((e-a:ℝ):ℂ) • b i := by
    rw [offset,LinearMap.sub_apply,LinearMap.smul_apply,
      Complex.ofReal_sub,sub_smul]
    exact congrArg (fun x => x - (a:ℂ) • b i) (h.symm.apply_eigenvectorBasis rfl i)
  have hs := hw.select (half_pos hd) hv (b.orthonormal.ne_zero i)
  have hl := h.levels.edges h.symm i
  apply PiLp.ext
  intro j
  by_cases hi : i.rev.val < 2
  · have hp : |e-a| < δ/2 := by
      obtain ⟨h₁,h₂⟩ := hl.1 hi
      unfold e
      rw [abs_lt]
      constructor <;> linarith [(abs_le.mp hc).1,(abs_le.mp hc).2]
    rw [ite_eq_left hp] at hs
    rw [ite_eq_left hi]
    exact congrFun hs j
  · have hp : ¬ |e-a| < δ/2 :=
      not_lt.mpr (le_trans (by unfold e; linarith [hl.2 (le_of_not_gt hi),(abs_le.mp hc).1] :
        δ/2 ≤ e-a) (le_abs_self _))
    rw [ite_eq_right hp] at hs
    rw [ite_eq_right hi]
    exact congrFun hs j

end Slice
end

section
variable {L H N : ℕ} {A B : Module.End ℂ (Space L H)}
    {P Q : Matrix (Config L H) (Config L H) ℂ} {a c d δ η : ℝ}
    {K J : Operators L H} {T U : Family L H}


def mean (A : Module.End ℂ (Space L H)) (P : Matrix (Config L H) (Config L H) ℂ) :=
  (P * matrixOf A).trace.re / P.trace.re

def occupiedSet (L H : ℕ) : Finset (Ix L H) := univ.filter (fun i => i.rev.val < 2)

theorem Lowest.trace (h : Lowest A P) :
    P.trace.re = ((occupiedSet L H).card:ℝ) := by
  rw [← inBasis_trace (h.symm.eigenvectorBasis rfl),h.diagonal h.symm,
    Matrix.trace,Complex.re_sum]
  simp [Matrix.diag_apply,Short.filledTwo,apply_ite Complex.re,occupiedSet]

theorem Lowest.positive (h : Lowest A P) (he : PairLevels A c η δ) : 0 < P.trace.re := by
  obtain ⟨_,hd,_⟩ := he
  rw [h.trace]
  apply Nat.cast_pos.mpr
  exact card_pos.mpr ⟨(⟨0,by omega⟩ : Ix L H).rev,mem_filter.mpr
    ⟨mem_univ _,by rw [Fin.rev_rev]; exact Nat.zero_lt_succ 1⟩⟩

theorem Lowest.sum (h : Lowest A P) :
    (P * matrixOf A).trace.re = ∑ i ∈ occupiedSet L H, h.symm.eigenvalues rfl i := by
  rw [← inBasis_trace (h.symm.eigenvectorBasis rfl),inBasis_mul,h.diagonal h.symm,
    Berry.levels (K := fun _ => A) 0 h.symm,Matrix.trace,Complex.re_sum,occupiedSet,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply,diagonal_mul,Short.filledTwo,diagonal_apply_eq]
  split <;> simp

theorem Lowest.mean_near (h : Lowest A P) (he : PairLevels A c η δ) :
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
end

section
variable {L H N : ℕ} {A B : Module.End ℂ (Space L H)}
    {P Q : Matrix (Config L H) (Config L H) ℂ} {a c d δ η : ℝ}
    {K J : Operators L H} {T U : Family L H}


open Flow

structure Physical (N : ℕ) (η δ : ℝ) (A : Module.End ℂ (Space L H))
    (P : Matrix (Config L H) (Config L H) ℂ) : Prop extends Lowest A P where
  data : ∃ c, Slice N η δ A c
  adj : Pᴴ = P
  idem : P * P = P
  rank : finrank ℂ (LinearMap.range P.toEuclideanLin) = 2
  sector : ∀ v, P.toEuclideanLin v ∈ chargeSpace L H N

theorem Slice.physical (h : Slice N η δ A c) (hd : 0 < δ) (he : η ≤ δ/128)
    (hc : |c-a| ≤ δ/16) :
    Physical N η δ A (contour (δ/2) (matrixOf (offset A a))) := by
  obtain ⟨ha,hw⟩ := h.window hd he hc
  obtain ⟨V,hv,hr,hb⟩ := h.bounds
  let P := contour (δ/2) (matrixOf (offset A a))
  let Q := P.toEuclideanLin
  have hg := half_pos hd
  have hu (v) (hi : v ∈ V) (hn : v ≠ 0) : form (offset A a) v < δ/2*‖v‖^2 := by
    have hh := (hb.shift hc (D := 0) (by linarith)).upper v hi
    exact lt_of_le_of_lt hh (mul_lt_mul_of_pos_right (by linarith) (pow_pos (norm_pos_iff.mpr hn) _))
  refine ⟨h.lowest hd he hc,⟨c,h⟩,hw.adj hg,hw.idem hg,?_,?_⟩
  · have hi : Function.Injective (Q.comp V.subtype) := fun v w eq =>
      Subtype.ext (hw.injOn hg hu v.property w.property eq)
    have hl : LinearMap.range (Q.comp V.subtype) ≤ LinearMap.range Q := by
      rintro _ ⟨w,rfl⟩
      exact ⟨w.val,rfl⟩
    have hl' := Submodule.finrank_mono hl
    rw [LinearMap.finrank_range_of_inj hi,hr] at hl'
    exact le_antisymm (hw.rank hg) hl'
  · intro v
    obtain ⟨w,hw',hh⟩ := hw.surjOn hg hr hu v
    have hz : Conserves (1 : Module.End ℂ (Space L H)) := fun _ => rfl
    have hq := hw.preserves hg (h.charge.sub (hz.smul (a:ℂ)))
    rw [← hh]
    exact hq.sector N w (hv hw')

theorem Physical.positive (h : Physical N η δ A P) : 0 < P.trace.re := by
  obtain ⟨c,hc⟩ := h.data
  exact h.toLowest.positive hc.levels

theorem Physical.fix (h : Physical N η δ A P) {v : Space L H}
    (hv : v ∈ LinearMap.range P.toEuclideanLin) : P.toEuclideanLin v = v := by
  obtain ⟨w,rfl⟩ := hv
  have hi : (P*P).toEuclideanLin = P.toEuclideanLin.comp P.toEuclideanLin :=
    Matrix.toLpLin_mul 2 2 2 _ _
  exact LinearMap.congr_fun (hi.symm.trans (congrArg Matrix.toEuclideanLin h.idem)) w
end

end FCI.Bose.Spin
