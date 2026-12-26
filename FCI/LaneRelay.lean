module

public import FCI.LaneScope

/-!
# Composition of active and inactive observations in the same unitary frame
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

def station (θ : Twist) (c : Cell L H) (p q : Point) (A : EndC L H) :=
  translate θ (place c q - place c p) A

theorem station_tail {d u : Point} (ha : SqrtTail (place c d) 0 r l 1 A)
    (θ : Twist) : SqrtTail (place c u) 0 r l 1 (station θ c d u A) := by
  have he := shift_tail (represents θ (place c u - place c d)) ha
  rwa [show place c d + (place c u - place c d) = place c u by abel] at he

theorem station_relay {d u v : Point} (ha : SqrtTail (place c d) 0 r l 1 A) (θ : Twist) :
    translate θ (place c v - place c u) (station θ c d u A) = station θ c d v A := by
  rw [station,translate_add θ _ _ ha.global,
    show place c u - place c d + (place c v - place c u) = place c v - place c d by abel]
  rfl

structure Letters (θ : Twist) (c : Cell L H) (s : Finset ι) (x y : ι → Point) (f : ι → Fin W)
    (r l ε δ : ℝ) (V : EndC L H) : Prop where
  unit : V ∈ _root_.unitary (EndC L H)
  ground_mem : ∀ {n w}, w ∈ ground L H θ n → V w ∈ ground L H θ n
  onLetter : ∀ i ∈ s, ∀ {n w}, w ∈ ground L H θ n → ‖w‖ = 1 →
    ∀ A, SqrtTail (place c (x i)) 0 r l 1 A →
    |‖A w‖^2 - ‖station θ c (x i) (target (y i) (f i)) A (V w)‖^2| ≤ ε
  offLetter : ∀ i ∈ s, ∀ {n w}, w ∈ ground L H θ n → ‖w‖ = 1 →
    ∀ A, SqrtTail (place c (x i)) 0 r l 1 A → ∀ j ≠ f i,
    |‖station θ c (x i) (gate (y i) j (f i)) A w‖^2 -
      ‖station θ c (x i) (target (y i) j) A (V w)‖^2| ≤ δ

variable {f : ι → Fin W} {ε δ a : ℝ}

theorem letters (hu : Carries θ c s x y r l ε U)
    (hs : ∀ i ∈ s, ∀ j, Still θ (place c (gate (y i) j (f i))) r l δ U)
    (hv : Carries θ c (s ×ˢ univ) (initial y f) (final y) r l a V) :
    Letters θ c s x y f r l (ε+a) (δ+a) (V*U) := by
  have step (i : ι) (hi : i ∈ s) (j : Fin W) {n w} (hw : w ∈ ground L H θ n)
      (hn : ‖w‖ = 1) (A) (ha : SqrtTail (place c (x i)) 0 r l 1 A) :
      |‖station θ c (x i) (start (y i) j (f i)) A (U w)‖^2 -
        ‖station θ c (x i) (target (y i) j) A (V (U w))‖^2| ≤ a := by
    have he := hv.2.2 (i,j) (mem_product.mpr ⟨hi,mem_univ _⟩) (hu.2.1 hw)
      ((unit_vec hu.1 _).trans hn) _ (station_tail ha θ)
    rw [station_relay ha θ] at he
    exact he
  refine ⟨mul_mem hv.1 hu.1,fun {_ _} hw => hv.2.1 (hu.2.1 hw),?_,?_⟩
  · intro i hi n w hw hn A ha
    have he := step i hi (f i) hw hn A ha
    rw [Lanes.start,ite_eq_left rfl] at he
    rw [mul_apply_eq_comp]
    exact (abs_sub_le ..).trans (add_le_add (hu.2.2 i hi hw hn A ha) he)
  · intro i hi n w hw hn A ha j hj
    have he := step i hi j hw hn A ha
    rw [Lanes.start,ite_eq_right hj] at he
    rw [mul_apply_eq_comp]
    exact (abs_sub_le ..).trans (add_le_add (hs i hi j hw hn _ (station_tail ha θ)) he)

end Motion
end FCI.Box
