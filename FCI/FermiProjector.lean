module

public import FCI.Cross
public import FCI.Cancellation

/-!
# Spectral Hall formula for the three lowest eigenvalues

The cluster may move in energy. Only differences between eigenvalues
on opposite sides of the gap are inverted.
-/

@[expose] public section
noncomputable section
open Module Matrix Finset Filter Topology
namespace FCI.Berry
open Box

variable {L H : ℕ} {K : Operators L H} {P : Family L H}

structure FermiProjector (K : Operators L H) (P : Family L H) : Prop where
  smooth : Smooth P
  hamiltonian : Smooth (fun t => matrixOf (K t))
  hermitian : ∀ t, (K t).IsSymmetric
  idem : ∀ t, P t * P t = P t
  fill : ∀ t (ha : (K t).IsSymmetric),
    inBasis (ha.eigenvectorBasis rfl) (P t) = diagonal occupied
  gap : ∀ t (ha : (K t).IsSymmetric) (i j : Ix L H), i.rev.val < 3 → 3 ≤ j.rev.val →
    ha.eigenvalues rfl i < ha.eigenvalues rfl j

namespace FermiProjector
variable (h : FermiProjector K P)
include h

theorem commute (t : Twist) :
    matrixOf (K t) * P t = P t * matrixOf (K t) := by
  have ha := h.hermitian t
  apply (inBasis (ha.eigenvectorBasis rfl)).injective
  rw [inBasis_mul,inBasis_mul,levels t ha,h.fill t ha,diagonal_mul_diagonal,diagonal_mul_diagonal]
  simp only [mul_comm]

theorem within_zero (t : Twist) (ha : (K t).IsSymmetric) (d : Twist)
    (i j : Ix L H) (hi : i.rev.val < 3) (hj : j.rev.val < 3) :
    gradientEntry ha P d i j = 0 := by
  have hi' : (fun u => P u * P u) = P := funext fun u => h.idem u
  have he := D_mul h.smooth h.smooth d t
  rw [hi'] at he
  have hh := congrArg (fun A => inBasis (ha.eigenvectorBasis rfl) A i j) he
  simp only [map_add,inBasis_mul,h.fill t ha,Matrix.add_apply,mul_diagonal,
    diagonal_mul,occupied,ite_eq_left hi,ite_eq_left hj,one_mul,mul_one] at hh
  exact (add_eq_left.mp hh.symm)

theorem cross_current (t : Twist) (ha : (K t).IsSymmetric) (d : Twist) (i j : Ix L H) :
    rateEntry ha d i j * occupied j + gradientEntry ha P d i j * (ha.eigenvalues rfl j:ℂ) =
    occupied i * rateEntry ha d i j + (ha.eigenvalues rfl i:ℂ) * gradientEntry ha P d i j := by
  have he := D_mul h.hamiltonian h.smooth d t
  rw [funext (h.commute),D_mul h.smooth h.hamiltonian] at he
  have hh := congrArg (fun A => inBasis (ha.eigenvectorBasis rfl) A i j) he
  simp only [map_add,inBasis_mul,h.fill t ha,levels t ha,Matrix.add_apply,mul_diagonal,
    diagonal_mul] at hh
  simp only [rateEntry,current,gradientEntry,map_neg,Matrix.neg_apply]
  linear_combination hh

theorem both_directions (t : Twist) (ha : (K t).IsSymmetric) (d : Twist)
    (i j : Ix L H) (hi : i.rev.val < 3) (hj : 3 ≤ j.rev.val) :
    rateEntry ha d i j =
        (↑(ha.eigenvalues rfl j - ha.eigenvalues rfl i):ℂ) * gradientEntry ha P d i j ∧
      rateEntry ha d j i =
        (↑(ha.eigenvalues rfl j - ha.eigenvalues rfl i):ℂ) * gradientEntry ha P d j i := by
  have h₁ := h.cross_current t ha d i j
  have h₂ := h.cross_current t ha d j i
  simp only [occupied,ite_eq_left hi,ite_eq_right (not_lt.mpr hj),one_mul,mul_one,zero_mul,
    mul_zero,zero_add] at h₁ h₂
  push_cast
  constructor
  · linear_combination -h₁
  · linear_combination h₂

theorem curvature_sum (t : Twist) (ha : (K t).IsSymmetric) :
    curvature P t =
      ∑ i, ∑ j, occupied i * antisym (gradientEntry ha P dx) (gradientEntry ha P dy) i j := by
  rw [curvature,← inBasis_trace (ha.eigenvectorBasis rfl),inBasis_mul,map_sub,inBasis_mul,
    inBasis_mul,h.fill t ha]
  simp only [Matrix.trace,diag_apply,diagonal_mul]
  simp only [Matrix.sub_apply,Matrix.mul_apply,
    ← Finset.sum_sub_distrib,Finset.mul_sum,antisym,gradientEntry]

theorem rate_limit (t : Twist) (ha : (K t).IsSymmetric) :
    Tendsto (rateHall K t ha) (𝓝[>] 0) (𝓝 (equalHall P t)) := by
  have he (η) : rateHall K t ha η = (2*(Real.pi:ℂ)/(3*Complex.I)) *
      ∑ i, ∑ j, offContribution (ha.eigenvalues rfl) (rateEntry ha dx) (rateEntry ha dy) i j η :=
    cancel_intra _ _ _ η
  rw [funext he,equalHall,h.curvature_sum t ha]
  norm_num only [Nat.cast_ofNat]
  apply tendsto_const_nhds.mul
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j _
  apply off_limit
  · exact fun hi hj => ⟨h.within_zero t ha dx i j hi hj,h.within_zero t ha dy i j hi hj⟩
  · intro hi hj
    exact h.gap t ha i j hi hj
  · intro hi hj
    obtain ⟨hx,hx'⟩ := h.both_directions t ha dx i j hi hj
    obtain ⟨hy,hy'⟩ := h.both_directions t ha dy i j hi hj
    rw [antisym,hx,hx',hy,hy',antisym]
    ring

end FermiProjector
end FCI.Berry
