module

public import FCI.GuardWalk
public import FCI.LaneWalk

/-!
# Room for the guard sites outside the entire initial square
-/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open Fock _root_.FCI.Frame Jets Harmonic

variable {L H : ℕ}

namespace Motion

open Matrix
variable [NeZero L] [NeZero H] (θ : Twist) (u v z : ℂ)

open Flow Cooling Screen MetricPath Routing

set_option exponentiation.threshold 4096

variable {ι : Type} {s : Finset ι} {b B : ℕ} {x y : ι → Point} {c : Cell L H}

variable {θ} {r l : ℝ} {m W n N : ℕ} {w : Space L H}
   {A U V : EndC L H} {p : List ℕ}

open Lanes

omit [NeZero L] [NeZero H] in
theorem lane_bounds (hw : 32768 ≤ W) : 2*W ≤ W^2 ∧
    Routing.span W ≤ side (W^2) ∧ Routing.span (2*W) ≤ side (W^2) := by
  have h : 2*W ≤ W^2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
  have hh : W^1024 ≤ (W^2)^1024 := Nat.pow_le_pow_left (by omega) _
  have hx := Nat.pow_le_pow_left h 1024
  unfold Routing.span side
  omega

theorem remote_gate (hw : 32768 ≤ W) {d : Point}
    (hd : InBox (Routing.span W) d) (j a : Fin W)
    (hy : ∀ i ∈ s, InBox (Routing.span W) (y i)) :
    Remote (W^2) s y (gate d j a) := by
  have hf := (fit hw hd j a).2.1
  have hr := (lane_bounds hw).2.2
  refine ⟨⟨hf.1.trans_le hr,hf.2.trans_le hr⟩,?_⟩
  intro i hi u hu h
  have hh := hu.1.trans_lt (hy i hi).1
  have hv : (W^2)^2 ≤ W^1024 := by
    rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by decide)
  have hh' := h.1.2
  simp only [gate,Lanes.reach,Routing.span] at hh hh'
  omega

theorem remote_support (hf : Fits L H (W^2)) (hw : 32768 ≤ W)
    {d u : Point} (hd : InBox (Routing.span W) d) (hu : InBox (Routing.span W) u)
    (j a : Fin W) (c : Cell L H) :
    ((W^2:ℕ):ℝ)^2 < sep (place c (gate d j a)) (place c u) := by
  have hh := remote_gate (s := {()}) (y := fun _ => u) hw hd j a (fun _ _ => hu)
  have h₁ := (lane_bounds hw).2.1
  by_contra! he
  exact hh.2 () (by simp) u le_rfl
    (hf.close ⟨hu.1.trans_le h₁,hu.2.trans_le h₁⟩ hh.1 le_rfl
      (by rw [sep_self]; positivity) he)

theorem Guarded.last (h : Guarded L H θ (W^2) m r) (hw : 32768 ≤ W)
    (hm : m ≤ W) (hl : 512*l ≤ W) (hy : ∀ i ∈ s, InBox (Routing.span W) (y i))
    (ha : Apart (W^40) s y) (f : ι → Fin W) (c : Cell L H) :
    ∃ V, Carries θ c (s ×ˢ univ) (initial y f) (final y) r l (spend (program W)) V := by
  have ht := lane_bounds hw
  refine Ready.walk (Guarded.ready h) (Lanes.walk hw hy ha f) ?_ ?_ c
  · intro b hb
    rw [program_range hb]
    exact ⟨by omega,ht.1,hl.trans (Nat.cast_le.mpr (by omega))⟩
  · intro q hq
    have hi := (fit hw (hy q.1 (mem_product.mp hq).1) q.2 (f q.1)).2.2
    exact ⟨hi.1.trans_le ht.2.2,hi.2.trans_le ht.2.2⟩

end Motion
end FCI.Box
