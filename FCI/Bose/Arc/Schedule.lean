module

public import FCI.Bose.Arc.Combine

/-!
# Uniform simultaneous transport in arbitrary rectangles
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical.Arc
open Box Fock Flow Cooling Screen Routing
open _root_.FCI.Frame
open Box.Motion (Schedule place coords side gaugeSize Quiet Palette Params)
set_option exponentiation.threshold 4096
variable {L H : ℕ} [NeZero L] [NeZero H] {θ : Twist}
variable {r C l : ℝ} {a d : Site} {u x z : Cell L H} {m b B : ℕ} {f : Schedule L H}

theorem identify_move {u : Point} (hl : C+8 < (L:ℝ)) (hh : C+8 < (H:ℝ))
    (ha : ‖Z a‖ ≤ C) (hu : InBox 2 u) (he : cellOf L H (coords u) = cellOf L H a) :
    a = coords u := by
  have h : cellOf L H (a - coords u) = 0 := by rw [map_sub,he,sub_self]
  have hv := Motion.size_Z hu
  norm_num at hv
  have hb : ‖Z (a-coords u)‖ ≤ C+8 := by
    rw [sub_eq_add_neg,Z_add,Z_neg,← sub_eq_add_neg]
    exact (norm_sub_le ..).trans (add_le_add ha hv)
  exact sub_eq_zero.mp (cellOf_small h (hb.trans_lt hl) (hb.trans_lt hh))

theorem uniform_guarded (hr : 0 < r) :
    ∃ m : ℕ, 32768 ≤ m ∧ ∀ (L H B : ℕ) [NeZero L] [NeZero H],
      m ≤ B → Motion.Fits L H B → ∀ θ, Guarded L H θ B m r := by
  obtain ⟨P⟩ := Motion.parameters
  obtain ⟨C,hc,hv⟩ := Motion.palette P
  obtain ⟨m,hm⟩ := together hr hc
  obtain ⟨i,hi⟩ := exists_nat_gt (C+8)
  refine ⟨32768+i+m,by omega,?_⟩
  intro L H B _ _ hB hf θ ι s x y b l hb hbB hl hy hw c
  obtain ⟨_,_,hL,hH⟩ := sides hf hbB
  obtain ⟨f,hf',hq,hs⟩ := Motion.make_schedule hf hv hbB (by omega) hy hw c
  obtain ⟨U,hU,hu⟩ := hm (by omega : m ≤ b) hbB hf θ f hf'.magnitude
  refine ⟨U,⟨hU.1,fun {_ _} hv => hU.2 hv,?_⟩,?_⟩
  · obtain ⟨j,k,hj,_⟩ := hw
    intro p hp n w hw' hn A ha
    obtain ⟨z,hz,he,ht⟩ := hs p hp
    have he' := he
    rw [(hj p hp).2.1,Motion.place_add] at he'
    have heq := identify_move (hi.trans_le (Nat.cast_le.mpr (by omega : i ≤ L)))
      (hi.trans_le (Nat.cast_le.mpr (by omega : i ≤ H))) hz.norm (hj p hp).1
      (add_left_cancel he')
    rw [he,add_sub_cancel_left,heq]
    rw [heq] at ht
    exact hu le_rfl hbB hl (hj p hp).1 ht hw' hn A ha
  · intro p hp hq' n w hw' hn A ha
    have he := hu hbB le_rfl (hl.trans (Nat.cast_le.mpr hbB))
      (show InBox 2 (0,0) from ⟨by decide,by decide⟩)
      (hq.guard hf hbB hy hp hq') hw' hn A ha
    rw [show coords (0,0) = 0 by rfl,map_zero,translate_zero θ ha.global] at he
    exact he

theorem uniform_motion (hr : 0 < r) :
    ∃ m : ℕ, 32768 ≤ m ∧ ∀ (L H B : ℕ) [NeZero L] [NeZero H],
      m ≤ B → Motion.Fits L H B → ∀ θ, Ready L H θ B m r := by
  obtain ⟨m,hm,h⟩ := uniform_guarded hr
  exact ⟨m,hm,fun L H B _ _ hB hf θ => Guarded.ready (h L H B hB hf θ)⟩

end FCI.Bose.Canonical.Arc
