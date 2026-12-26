module

public import FCI.Bose.Short.Cancel
public import FCI.Bose.Short.Frame

/-!
# Two-level spectral response along a gapped deformation
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Short
open Matrix Box Berry Level Fock

variable {L H : ℕ} {K : Operators L H} {P : Family L H}

structure Doublet (K : Operators L H) (P : Family L H) : Prop where
  smooth : Smooth P
  hamiltonian : Smooth (fun t => matrixOf (K t))
  hermitian : ∀ t, (K t).IsSymmetric
  idem : ∀ t, P t * P t = P t
  fill : ∀ t (ha : (K t).IsSymmetric),
    inBasis (ha.eigenvectorBasis rfl) (P t) = Matrix.diagonal filledTwo
  gap : ∀ t (ha : (K t).IsSymmetric) (i j : Ix L H), i.rev.val < 2 → 2 ≤ j.rev.val →
    ha.eigenvalues rfl i < ha.eigenvalues rfl j

namespace Doublet
variable (h : Doublet K P)
include h

theorem commute (t : Twist) :
    matrixOf (K t) * P t = P t * matrixOf (K t) := by
  have ha := h.hermitian t
  apply (inBasis (ha.eigenvectorBasis rfl)).injective
  rw [inBasis_mul,inBasis_mul,levels t ha,h.fill t ha,diagonal_mul_diagonal,diagonal_mul_diagonal]
  simp only [mul_comm]

theorem within_zero (t : Twist) (ha : (K t).IsSymmetric) (d : Twist)
    (i j : Ix L H) (hi : i.rev.val < 2) (hj : j.rev.val < 2) :
    gradientEntry ha P d i j = 0 := by
  have hi' : (fun u => P u * P u) = P := funext fun u => h.idem u
  have he := D_mul h.smooth h.smooth d t
  rw [hi'] at he
  have hh := congrArg (fun A => inBasis (ha.eigenvectorBasis rfl) A i j) he
  simp only [map_add,inBasis_mul,h.fill t ha,Matrix.add_apply,mul_diagonal,
    diagonal_mul,filledTwo,ite_eq_left hi,ite_eq_left hj,one_mul,mul_one] at hh
  exact (add_eq_left.mp hh.symm)

theorem cross_current (t : Twist) (ha : (K t).IsSymmetric) (d : Twist) (i j : Ix L H) :
    rateEntry ha d i j * filledTwo j + gradientEntry ha P d i j * (ha.eigenvalues rfl j:ℂ) =
    filledTwo i * rateEntry ha d i j + (ha.eigenvalues rfl i:ℂ) * gradientEntry ha P d i j := by
  have he := D_mul h.hamiltonian h.smooth d t
  rw [funext (h.commute),D_mul h.smooth h.hamiltonian] at he
  have hh := congrArg (fun A => inBasis (ha.eigenvectorBasis rfl) A i j) he
  simp only [map_add,inBasis_mul,h.fill t ha,levels t ha,Matrix.add_apply,mul_diagonal,
    diagonal_mul] at hh
  simp only [rateEntry,current,gradientEntry,map_neg,Matrix.neg_apply]
  linear_combination hh

theorem both_directions (t : Twist) (ha : (K t).IsSymmetric) (d : Twist)
    (i j : Ix L H) (hi : i.rev.val < 2) (hj : 2 ≤ j.rev.val) :
    rateEntry ha d i j =
        (↑(ha.eigenvalues rfl j - ha.eigenvalues rfl i):ℂ) * gradientEntry ha P d i j ∧
      rateEntry ha d j i =
        (↑(ha.eigenvalues rfl j - ha.eigenvalues rfl i):ℂ) * gradientEntry ha P d j i := by
  have h₁ := h.cross_current t ha d i j
  have h₂ := h.cross_current t ha d j i
  simp only [filledTwo,ite_eq_left hi,ite_eq_right (not_lt.mpr hj),one_mul,mul_one,zero_mul,
    mul_zero,zero_add] at h₁ h₂
  push_cast
  constructor
  · linear_combination -h₁
  · linear_combination h₂

theorem curvature_sum (t : Twist) (ha : (K t).IsSymmetric) :
    curvature P t =
      ∑ i, ∑ j, filledTwo i * antisym (gradientEntry ha P dx) (gradientEntry ha P dy) i j := by
  rw [curvature,← inBasis_trace (ha.eigenvectorBasis rfl),inBasis_mul,map_sub,inBasis_mul,
    inBasis_mul,h.fill t ha]
  simp only [Matrix.trace,diag_apply,diagonal_mul]
  simp only [Matrix.sub_apply,Matrix.mul_apply,
    ← Finset.sum_sub_distrib,Finset.mul_sum,antisym,gradientEntry]

theorem rate_limit (t : Twist) (ha : (K t).IsSymmetric) :
    Tendsto (pairRate K t ha) (𝓝[>] 0) (𝓝 (equalHall P t)) := by
  have he (η) : pairRate K t ha η = (2*(Real.pi:ℂ)/(2*Complex.I)) *
      ∑ i, ∑ j, crossPair (ha.eigenvalues rfl) (rateEntry ha dx) (rateEntry ha dy) i j η :=
    cancel_internal _ _ _ η
  rw [funext he,equalHall,h.curvature_sum t ha]
  norm_num only [Nat.cast_ofNat]
  apply tendsto_const_nhds.mul
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j _
  apply cross_limit
  · exact fun hi hj => ⟨h.within_zero t ha dx i j hi hj,h.within_zero t ha dy i j hi hj⟩
  · intro hi hj
    exact h.gap t ha i j hi hj
  · intro hi hj
    obtain ⟨hx,hx'⟩ := h.both_directions t ha dx i j hi hj
    obtain ⟨hy,hy'⟩ := h.both_directions t ha dy i j hi hj
    rw [antisym,hx,hx',hy,hy',antisym]
    ring

end Doublet

variable {N : ℕ} {R : ℝ}

theorem PairTransport.doublet (h : PairTransport N K R) :
    Doublet K (circleBand K R) := by
  refine ⟨h.smooth_proj,h.smooth,h.symm,fun t => (h.window t).idem h.positive,?_,?_⟩
  · intro t ha
    apply inBasis_diag
    intro i
    have he := (h.window t).action h.positive i
    rw [circleBand,he,filledTwo]
    split <;> simp
  intro t ha i j hi hj
  have hw : PairWindow ha R := h.window t
  exact ((le_abs_self _).trans_lt ((hw i).1 hi)).trans ((hw j).2 hj)

theorem PairTransport.occupied [NeZero L] [NeZero H] (h : PairTransport N K R)
    (hm : L*H = 2*N) (hc : ∀ t, Conserves (K t)) :
    OccupiedPair N K (circleBand K R) := by
  refine ⟨h.smooth_proj,h.smooth,fun t => ⟨?_,?_,(h.window t).adj h.positive,
    (h.window t).idem h.positive,h.charge hm hc t,h.rank hm t,hc t,h.symm t,
    h.doublet.fill t (h.symm t)⟩⟩
  · rw [circleBand,circleBand,h.first]
  · rw [circleBand,circleBand,h.second]


end FCI.Bose.Short
