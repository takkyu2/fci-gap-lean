module

public import FCI.Bose.Short.Window
public import FCI.ProjectFrame
public import FCI.Bose.DoubletFrame
public import FCI.Bose.Chemical
public import FCI.Bose.Spectrum

/-!
# Physical doublet from projection of the parent frame
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Short
open Matrix Level Fock Berry Box

variable {L H N : ℕ} [NeZero L] [NeZero H] {R : ℝ}
  {K : Twist → Module.End ℂ (Space L H)}

structure PairTransport (N : ℕ) (K : Twist → Module.End ℂ (Space L H)) (R : ℝ) : Prop where
  positive : 0 < R
  smooth : Smooth (fun t => matrixOf (K t))
  first : ∀ t, K (turnX t) = K t
  second : ∀ t, K (turnY t) = K t
  symm : ∀ t, (K t).IsSymmetric
  window : ∀ t, PairWindow (symm t) R
  upper : ∀ t v, v ∈ ground L H t N → v ≠ 0 → form (K t) v < R*‖v‖^2

namespace PairTransport
variable (h : PairTransport N K R) (hm : L*H = 2*N) (b : Basis₂ L H N)
include h

omit [NeZero L] [NeZero H] in
theorem smooth_proj : Smooth (circleBand K R) :=
  smooth_contour h.positive.le h.smooth (fun t => (h.window t).separated)

include hm

theorem rank (t : Twist) :
    finrank ℂ (LinearMap.range (circleBand K R t).toEuclideanLin) = 2 := by
  let W := ground L H t N
  let Q := (circleBand K R t).toEuclideanLin
  have hi : Function.Injective (Q.comp W.subtype) := fun v w he =>
    Subtype.ext ((h.window t).injOn h.positive (h.upper t) v.property w.property he)
  have hl : LinearMap.range (Q.comp W.subtype) ≤ LinearMap.range Q := by
    rintro _ ⟨w,rfl⟩
    exact ⟨w.val,rfl⟩
  have hr := Submodule.finrank_mono hl
  rw [LinearMap.finrank_range_of_inj hi,show finrank ℂ W = 2 from ground_two hm t] at hr
  exact le_antisymm ((h.window t).rank h.positive) hr

theorem charge (hc : ∀ t, Conserves (K t)) (t : Twist) (v : Space L H) :
    (circleBand K R t).toEuclideanLin v ∈ chargeSpace L H N := by
  obtain ⟨w,hw,he⟩ := (h.window t).surjOn h.positive (ground_two hm t) (h.upper t) v
  rw [circleBand,← he]
  exact ((h.window t).preserves h.positive (hc t)).sector N w (ground_sector L H N t hw)

theorem frame : Berry.Frame (fun t => circleBand K R t * columns b t) := by
  refine ⟨h.smooth_proj.mul (columns_frame b).smooth,?_⟩
  intro t u v huv
  rw [← mulVec_mulVec,← mulVec_mulVec] at huv
  have hg (x) : WithLp.toLp 2 (columns b t *ᵥ x) ∈ ground L H t N :=
    (columns_range b hm t).le (Set.mem_range_self x)
  have he := (h.window t).injOn h.positive (h.upper t) (hg u) (hg v) (PiLp.ext (congrFun huv))
  exact (columns_frame b).inj t (congrArg WithLp.ofLp he)

theorem proj_eq (t : Twist) :
    proj (fun u => circleBand K R u * columns b u) t = circleBand K R t := by
  let Y := fun u => circleBand K R u * columns b u
  let Q := circleBand K R t
  have hi : Q * Q = Q := (h.window t).idem h.positive
  have ha : Qᴴ = Q := (h.window t).adj h.positive
  have hf : Berry.Frame Y := h.frame hm b
  have hl : Q * proj Y t = proj Y t := by
    rw [proj,← Matrix.mul_assoc,show Q * Y t = Y t from
      show Q * (Q * columns b t) = Q * columns b t by rw [← Matrix.mul_assoc,hi]]
  have hr : proj Y t * Q = Q := by
    apply mulVec_injective
    funext v
    rw [← mulVec_mulVec,hf.fixed]
    obtain ⟨w,hw,he⟩ := (h.window t).surjOn h.positive (ground_two hm t) (h.upper t)
      (WithLp.toLp 2 v)
    obtain ⟨a,ha⟩ : ⇑w ∈ Set.range (columns b t).mulVec := (columns_range b hm t).ge hw
    refine ⟨a,?_⟩
    change (Q * columns b t) *ᵥ a = _
    rw [← mulVec_mulVec,ha]
    exact congrArg WithLp.ofLp he
  have he := congrArg Matrix.conjTranspose hl
  rw [conjTranspose_mul,Berry.Frame.adj,ha,hr] at he
  exact he.symm

theorem flux :
    chern (circleBand K R) = 1 ∧ avg (equalHall (circleBand K R)) = 1/2 := by
  let Y := fun t => circleBand K R t * columns (basis₂ hm) t
  let c := basis₂ hm
  have he : proj Y = circleBand K R := funext (h.proj_eq hm c)
  have hf : Berry.Frame Y := h.frame hm c
  rw [← he]
  apply hf.pairFlux
  · let S := LinearMap.toMatrix c c (cycle L H 0 N (0,-1))
    have hh (t : Twist) : columns c (turnX t) = cis (t.2/4) • (columns c t * S) := by
      ext s i : 1
      rw [Matrix.smul_apply,columns_cycle]
      exact congrArg (observe s) (transitionX hm t (c i))
    apply hf.pairX S
    · intro t
      change circleBand K R (turnX t) * columns c (turnX t) =
        _ • ((circleBand K R t * columns c t) * S)
      rw [hh,circleBand,h.first,Matrix.mul_smul,Matrix.mul_assoc,circleBand]
    · intro t
      rw [he,circleBand,circleBand,h.first]
  · let S := LinearMap.toMatrix c c (cycle L H 0 N (1,0))
    have hh (t : Twist) : columns c (turnY t) = cis (-t.1/4) • (columns c t * S) := by
      ext s i : 1
      rw [Matrix.smul_apply,columns_cycle]
      exact congrArg (observe s) (transitionY hm t (c i))
    apply hf.pairY S
    · intro t
      change circleBand K R (turnY t) * columns c (turnY t) =
        _ • ((circleBand K R t * columns c t) * S)
      rw [hh,circleBand,h.second,Matrix.mul_smul,Matrix.mul_assoc,circleBand]
    · intro t
      rw [he,circleBand,circleBand,h.second]

end PairTransport

variable {μ δ : ℝ}

theorem of_small_shift (hd : 0 < δ)
    (ha : Smooth (fun t => matrixOf (K t)))
    (hx : ∀ t, K (turnX t) = K t) (hy : ∀ t, K (turnY t) = K t)
    (hc : ∀ t, PairCluster (K t) (δ/8) (3*δ/4))
    (he : ∀ t, Small (K t - hard L H t μ N) (δ/8)) :
    PairTransport N K (δ/2) := by
  choose hu hw using fun t => pair_window (hc t) hd
  refine ⟨by positivity,ha,hx,hy,hu,hw,fun t v hv hn => ?_⟩
  have hp := (abs_le.mp (he t v)).2
  rw [form,LinearMap.sub_apply,Bose.parent_kills hv μ,sub_zero] at hp
  exact hp.trans_lt (mul_lt_mul_of_pos_right (by linarith) (pow_pos (norm_pos_iff.mpr hn) _))


end FCI.Bose.Short
