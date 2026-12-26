module

public import FCI.RouteUnitary

/-!
# Simultaneous transport with better precision at distant stationary sites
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

variable {θ} {r l C : ℝ} {m : ℕ} {P : Params} {f : Schedule L H}

def Still (θ : Twist) (x : Cell L H) (r l ε : ℝ) (U : EndC L H) :=
  ∀ {n w}, w ∈ ground L H θ n → ‖w‖ = 1 → ∀ A : EndC L H,
    SqrtTail x 0 r l 1 A → |‖A w‖^2 - ‖A (U w)‖^2| ≤ ε

def Guarded (L H : ℕ) [NeZero L] [NeZero H] (θ : Twist) (B m : ℕ) (r : ℝ) :=
  ∀ {ι : Type} {s : Finset ι} {x y : ι → Point} {b : ℕ} {l : ℝ},
    m ≤ b → b ≤ B → 512*l ≤ b → (∀ i ∈ s, InBox (side B) (y i)) → Tick b s x y →
    ∀ c : Cell L H, ∃ U : EndC L H, Carries θ c s x y r l (Routing.fee b) U ∧
      ∀ p, InBox (side B) p → (∀ i ∈ s, ¬Near (2*B^2) (y i) p) →
        Still θ (place c p) r l (Routing.fee B) U

theorem Guarded.ready (h : Guarded L H θ B m r) : Ready L H θ B m r := by
  intro ι s x y b l hm hb hl hy hw c
  obtain ⟨U,hU,_⟩ := h hm hb hl hy hw c
  exact ⟨U,hU⟩

omit [NeZero L] [NeZero H] in
theorem larger_gauge (h : f.Bounded P C (gaugeSize C b)) (hc : 0 ≤ C) (hb : b ≤ B) :
    f.Bounded P C (gaugeSize C B) := by
  refine ⟨h.velocity,fun x => (h.magnitude x).trans ?_⟩
  unfold gaugeSize
  gcongr

theorem Quiet.guard (h : Quiet f c s y b) (hf : Fits L H B)
    (hb : b ≤ B) (hy : ∀ i ∈ s, InBox (side B) (y i))
    {p : Point} (hp : InBox (side B) p) (he : ∀ i ∈ s, ¬Near (2*B^2) (y i) p) :
    f.Matches (place c p + cellOf L H 0) (Z 0) B := by
  have hz (z : Cell L H) (hs : sep (place c p) z ≤ (B:ℝ)^2) :
      f.vel z = 0 ∧ f.q z = 0 := by
    refine h z (fun i hi hx => he i hi (hf.close (hy i hi) hp le_rfl ?_ hs))
    exact hx.trans (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hb) 2)
  rw [map_zero,add_zero]
  intro z hs
  have h₀ := hz (place c p) (by rw [sep_self]; positivity)
  simp [(hz z hs).1,(hz z hs).2,h₀.2,skew]

end Motion
end FCI.Box
