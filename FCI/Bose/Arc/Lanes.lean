module

public import FCI.Bose.Arc.Schedule
public import FCI.LaneDimension

/-!
# Separated output channels with a common encoder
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
variable {ι : Type} {s : Finset ι} {b B : ℕ} {x y : ι → Point} {c : Cell L H}
open Lanes
open Box.Motion (lane_bounds remote_gate fee_scale combined_cost price_ge ratePrice recorded_rate)
variable {r l : ℝ} {m W n N : ℕ} {w : Space L H}
   {A U V : EndC L H} {p : List ℕ}

section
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
end

section
def station (θ : Twist) (c : Cell L H) (p q : Point) (A : EndC L H) :=
  translate θ (place c q - place c p) A

theorem station_tail {d u : Point} (ha : Spin.SqrtTail (place c d) 0 r l 1 A)
    (θ : Twist) : Spin.SqrtTail (place c u) 0 r l 1 (station θ c d u A) := by
  have he := shift_tail (represents θ (place c u - place c d)) ha
  rwa [show place c d + (place c u - place c d) = place c u by abel] at he

theorem station_relay {d u v : Point} (ha : Spin.SqrtTail (place c d) 0 r l 1 A) (θ : Twist) :
    translate θ (place c v - place c u) (station θ c d u A) = station θ c d v A := by
  rw [station,translate_add θ _ _ ha.global,
    show place c u - place c d + (place c v - place c u) = place c v - place c d by abel]
  rfl

structure Letters (θ : Twist) (c : Cell L H) (s : Finset ι) (x y : ι → Point) (f : ι → Fin W)
    (r l ε δ : ℝ) (V : EndC L H) : Prop where
  unit : V ∈ _root_.unitary (EndC L H)
  ground_mem : ∀ {n w}, w ∈ Bose.ground L H θ n → V w ∈ Bose.ground L H θ n
  onLetter : ∀ i ∈ s, ∀ {n w}, w ∈ Bose.ground L H θ n → ‖w‖ = 1 →
    ∀ A, Spin.SqrtTail (place c (x i)) 0 r l 1 A →
    |‖A w‖^2 - ‖station θ c (x i) (Lanes.target (y i) (f i)) A (V w)‖^2| ≤ ε
  offLetter : ∀ i ∈ s, ∀ {n w}, w ∈ Bose.ground L H θ n → ‖w‖ = 1 →
    ∀ A, Spin.SqrtTail (place c (x i)) 0 r l 1 A → ∀ j ≠ f i,
    |‖station θ c (x i) (gate (y i) j (f i)) A w‖^2 -
      ‖station θ c (x i) (Lanes.target (y i) j) A (V w)‖^2| ≤ δ

variable {f : ι → Fin W} {ε δ a : ℝ}

theorem letters (hu : Carries θ c s x y r l ε U)
    (hs : ∀ i ∈ s, ∀ j, Still θ (place c (gate (y i) j (f i))) r l δ U)
    (hv : Carries θ c (s ×ˢ univ) (initial y f) (final y) r l a V) :
    Letters θ c s x y f r l (ε+a) (δ+a) (V*U) := by
  have step (i : ι) (hi : i ∈ s) (j : Fin W) {n w} (hw : w ∈ Bose.ground L H θ n)
      (hn : ‖w‖ = 1) (A) (ha : Spin.SqrtTail (place c (x i)) 0 r l 1 A) :
      |‖station θ c (x i) (start (y i) j (f i)) A (U w)‖^2 -
        ‖station θ c (x i) (Lanes.target (y i) j) A (V (U w))‖^2| ≤ a := by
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
end

section
def Routes (θ : Twist) (c : Cell L H) (s : Finset ι) (x y : ι → Point)
    (W : ℕ) (r l ε : ℝ) :=
  (∀ i ∈ s, InBox (Routing.span W) (y i)) ∧ ∀ f : ι → Fin W,
    ∃ U, Letters θ c s x y f r l ε (17/(W:ℝ)^4) U
end

section
theorem Guarded.send (h : Guarded L H θ (W^2) m r) (hm : 32768 ≤ m)
    (hu : m ≤ b) (hb : b ≤ W) (hl : 512*l ≤ b)
    (hs : s.card ≤ W^1664) (hx : ∀ i ∈ s, InBox (W^1024) (x i))
    (ha : Apart (b^640) s x) (c : Cell L H) :
    ∃ t ⊆ s, s.card ≤ 2*t.card ∧ ∃ y, Routes θ c t x y W r l (3/(b:ℝ)) := by
  have hw : 32768 ≤ W := by omega
  have hh := lane_bounds hw
  obtain ⟨t,ht,hc,p,y,hp,hy,hd,hb',he⟩ := Routing.packing (hm.trans hu) hb hs hx ha
  have hk (e : ℕ) (he' : e ∈ p) :
      m ≤ e ∧ e ≤ W^2 ∧ 512*l ≤ e ∧ Routing.fee (W^2) ≤ Routing.fee e*(1/(W:ℝ)^4) := by
    obtain ⟨h₁,h₂⟩ := hb' e he'
    exact ⟨hu.trans h₁,h₂.trans (by omega),hl.trans (Nat.cast_le.mpr h₁),fee_scale (by omega) h₂⟩
  obtain ⟨U,hU,hU'⟩ := Guarded.walk h hp hk (fun i hi =>
    ⟨(hy i hi).1.trans_le hh.2.1,(hy i hi).2.trans_le hh.2.1⟩) c
  obtain ⟨h₁,h₂⟩ := combined_cost hw (by omega) hb he
  refine ⟨t,ht,hc,y,hy,fun f => ?_⟩
  obtain ⟨V,hV⟩ := Guarded.last h hw (hu.trans hb) (hl.trans (Nat.cast_le.mpr hb)) hy hd f c
  have e := letters hU (fun i hi j => hU' _ (remote_gate hw (hy i hi) j (f i) hy)) hV
  exact ⟨_,e.unit,e.ground_mem,fun i hi _ _ hv hn A ht => (e.onLetter i hi hv hn A ht).trans h₁,
    fun i hi _ _ hv hn A ht j hj => (e.offLetter i hi hv hn A ht j hj).trans h₂⟩
end

end FCI.Bose.Canonical.Arc
