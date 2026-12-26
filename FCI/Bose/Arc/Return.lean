module

public import FCI.Bose.Arc.Crossing
public import FCI.Bose.Arc.LiftOps

/-!
# Returning the entire transport to the original spin Hilbert space
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical.Arc
open Cooling Box Screen Fock Flow Flow.Resolution MeasureTheory Metric Radius
open _root_.FCI.Frame
variable {L H : ℕ} [NeZero L] [NeZero H] {c x : Cell L H} {a : Site}
variable {p : Plan L H} {m : Bool} {B s t l : ℝ}
variable {b : ℝ} {A U Y : EndD L H} {k : Book a} {w : Bandpass}
variable {n : ℕ} {v : Space L H} {T : EndC L H}

def Plan.enter (p : Plan L H) := pairing (p.mask false 0) (p.mask true 0) 0 (fun _ => 1)
def Plan.leave (p : Plan L H) (a : Site) :=
  pairing (p.mask false 1) (p.mask true 1) (cellOf L H a) (wrap p.t a (p.light a 1))

structure Passage (a : Site) (p : Plan L H) (B : ℝ) : Prop extends Safe a p B where
  first : EndAt p.t (p.frame a 0) (p.dual a 0) p.enter
  last : EndAt p.t (p.frame a 1) (p.dual a 1) (p.leave a)

theorem Safe.passage (h : Safe a p B)
    (h₀ : PairWeights (p.mask false 0) (p.mask true 0) 0)
    (h₁ : PairWeights (p.mask false 1) (p.mask true 1) (cellOf L H a)) :
    Passage a p B := by
  refine ⟨h,?_,?_⟩
  · have he : p.light a 0 = (fun _ => 1) := by ext; simp [Plan.light,phaseAt]
    have hq := h.line 0 (Set.left_mem_Icc.mpr zero_le_one)
    unfold Plan.dual
    rw [p.frame_eq,Complex.ofReal_zero,zero_mul,he] at hq ⊢
    exact start_at hq h₀ (fun i => norm_one)
  · have hq := h.line 1 (Set.right_mem_Icc.mpr zero_le_one)
    unfold Plan.dual
    rw [p.frame_eq,Complex.ofReal_one,one_mul] at hq ⊢
    exact end_at hq h₁ (h.light 1)

def Returns (a : Site) (p : Plan L H) (U : EndD L H) (T : EndC L H) : Prop :=
  T ∈ unitary (EndC L H) ∧ ∀ {n v}, Dark p.t n v →
    Dark p.t n (T v) ∧ (p.leave a).op (T v) = U (p.enter.op v)

theorem Passage.back (h : Passage a p B) (g : Crossing p k w B 0 1 U) :
    ∃ T, Returns a p U T := by
  let M := U.toLinearMap.comp p.enter.op
  let Y := h.last.iso.select.op.comp M
  let V := LinearMap.ker ((p.leave a).op.comp Y - M)
  have he (x : Space L H) : x ∈ V ↔ (p.leave a).op (Y x) = U (p.enter.op x) := by
    rw [show V = _ from rfl,LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]
    rfl
  have hy (x : V) : ‖Y x‖ = ‖x‖ := by
    rw [← h.last.iso.norm,(he x).mp x.2,unit_vec g.unit,h.first.iso.norm]
    rfl
  let J : V →ₗᵢ[ℂ] Space L H := ⟨Y.comp V.subtype,hy⟩
  let W := J.extend
  let T := W.toContinuousLinearMap
  have ht (x) : star T (T x) = x := by
    apply ext_inner_left ℂ
    intro y
    rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
    exact W.inner_map_map _ _
  have hu : T ∈ unitary (EndC L H) := by
    refine ⟨ContinuousLinearMap.ext ht,ContinuousLinearMap.ext fun x => ?_⟩
    obtain ⟨x,rfl⟩ := (LinearMap.injective_iff_surjective (f:=W.toLinearMap)).mp W.injective x
    change T (star T (T x)) = T x
    rw [ht]
  refine ⟨T,hu,fun {n v} hv => ?_⟩
  have hc : Conserves U.toLinearMap := fun x => DFunLike.congr_fun g.charge.eq x
  obtain ⟨hh,hn⟩ := h.first.embed hv
  have hG := (h.toSafe.ham_ground (Set.right_mem_Icc.mpr zero_le_one)).mp
    (g.lands _ (h.toSafe.ham_zero hh))
  obtain ⟨v',hv',hvU⟩ := h.last.extract hG
    (mem_sector.mp (hc.sector n _ (mem_sector.mpr hn)))
  have hvV := (he v).mpr (h.last.recovers hG.1)
  have hvW : T v = Y v := J.extend_apply ⟨v,hvV⟩
  rw [hvW,h.last.iso.inj (((he v).mp hvV).trans hvU.symm)]
  exact ⟨hv',hvU⟩

end FCI.Bose.Canonical.Arc
