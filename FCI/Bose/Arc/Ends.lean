module

public import FCI.Bose.Arc.Selector

/-!
# Identifying every charge sector of the two-layer kernel at a split endpoint
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical.Arc
open Box MeasureTheory Hol
open _root_.FCI.Frame
open Matrix
variable {L H : ℕ} {t : Twist} {z w : ℂ}
open Fock (Orb Hopping)
variable {X : Lift L H} {D : Drop L H}
variable [NeZero L] [NeZero H]
variable {e : Branch (Index L H) (SiteId L H)}
    {v : Space L H} {u : Double L H} {n : ℕ}

structure EndAt (t : Twist) (X : Lift L H) (D : Drop L H)
    (e : Branch (Index L H) (SiteId L H)) : Prop extends Inverts t X D where
  iso : e.Pure
  reduce : X = e.mat * Bose.plane L H t

namespace EndAt
variable (h : EndAt t X D e)
include h

theorem single : Xᴴ * X = Bose.plane L H t := by
  rw [h.reduce,conjTranspose_mul,(plane_proj _).symm,Matrix.mul_assoc,← Matrix.mul_assoc e.matᴴ,
    show e.matᴴ * e.mat = 1 from h.iso,Matrix.one_mul,(plane_proj _).idem]

theorem unpack : D = Xᴴ := by
  calc
    D = Xᴴ * (X*D) := by rw [← Matrix.mul_assoc,h.single,h.range_eq]
    _ = Xᴴ := by rw [← h.herm,← conjTranspose_mul,Matrix.mul_assoc,h.retract,h.lo]

theorem left : D * e.mat = Bose.plane L H t := by
  rw [h.unpack,h.reduce,conjTranspose_mul,Matrix.mul_assoc,
    show e.matᴴ * e.mat = 1 from h.iso,Matrix.mul_one,(plane_proj _).symm]

omit [NeZero L] [NeZero H] in
theorem compress : X*D = e.mat * D := by rw [h.reduce,Matrix.mul_assoc,h.range_eq]

omit [NeZero L] [NeZero H] in
theorem recovers (hu : Low (X*D) u) : e.op (h.iso.select.op u) = u := by
  rw [h.compress] at hu
  exact h.iso.recovers hu

set_option maxHeartbeats 600000 in
theorem low (v : Space L H) : Low (X*D) (e.op v) ↔ Low (Bose.plane L H t) v := by
  have he (i : SiteId L H) : Bose.row ((1-X*D : Mat L H) i) (e.op v) =
      e.op (e.c i • Bose.row ((1-Bose.plane L H t : Mono L H) (e.f i)) v) := by
    rw [e.pull]
    have hx : (1-X*D) * e.mat = e.mat * (1-Bose.plane L H t) := by
      rw [h.compress,Matrix.sub_mul,Matrix.mul_assoc,h.left,Matrix.one_mul,
        Matrix.mul_sub,Matrix.mul_one]
    change e.op (Bose.row (((1-X*D : Mat L H)*e.mat : Lift L H) i) v) = _
    rw [hx,Branch.row_split]
  constructor
  · intro hl i
    obtain ⟨j,hj,hc⟩ := h.iso.pick i
    have ht := hl j
    rw [he,hj,← map_zero e.op] at ht
    exact (smul_eq_zero.mp (h.iso.inj ht)).resolve_left hc
  · intro hl i
    rw [he,hl,smul_zero,map_zero]

theorem pair (z : ℂ) (v : Space L H) :
    takePair t D z (e.op v) = (coeff:ℂ) • envelope z • envelope z •
      e.op (diagonalPair t v z) := by
  have hu : beam t D z ᵥ* e.mat = envelope z • read L H t z := by
    rw [beam,dualRow,smul_vecMul,vecMul_vecMul,h.left,read_lower]
  have hx (v : Space L H) : Bose.row (beam t D z) (e.op v) = envelope z • e.op (Bose.probe L H t z v) := by
    rw [e.pull,hu,← map_smul]
    simp only [Bose.probe,row_apply,read,Pi.smul_apply,smul_eq_mul,smul_sum,mul_smul]
  simp only [takePair,LinearMap.smul_apply,LinearMap.comp_apply,hx,map_smul,diagonalPair]

theorem ground (v : Space L H) :
    Grounded t X D (e.op v) ↔ Low (Bose.plane L H t) v ∧ ∀ z, diagonalPair t v z = 0 := by
  have he : (coeff:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by unfold coeff; positivity)
  rw [Grounded,h.low]
  simp only [h.pair,smul_eq_zero,or_iff_right he,or_iff_right (envelope_ne _),
    h.iso.inj.eq_iff' (map_zero e.op)]

theorem embed (hv : Dark t n v) : Grounded t X D (e.op v) ∧ Fock.Sector n (e.op v) :=
  ⟨(h.ground v).mpr ⟨hv.low,hv.pair⟩,e.sector hv.sector⟩

theorem extract (hu : Grounded t X D u) (hn : Fock.Sector n u) :
    ∃ v, Dark t n v ∧ e.op v = u := by
  have he := h.recovers hu.1
  have hh := (h.ground (h.iso.select.op u)).mp (by rw [he]; exact hu)
  exact ⟨_,⟨hh.1,h.iso.select.sector hn,hh.2⟩,he⟩

end EndAt

end FCI.Bose.Canonical.Arc
