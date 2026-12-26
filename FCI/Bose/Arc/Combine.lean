module

public import FCI.Bose.Arc.Direction

/-!
# A simultaneous move on each of the three nonzero tick directions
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

theorem batch (hr : 0 < r) (hc : 0 ≤ C) (S : Finset Site) :
    ∃ m : ℕ, ∀ {L H : ℕ} [NeZero L] [NeZero H] {b B : ℕ}, m ≤ b → b ≤ B → Motion.Fits L H B →
      ∀ (θ : Twist) (f : Schedule L H), (∀ y, ‖f.q y‖ ≤ gaugeSize C b) →
      ∃ U, Respects θ U ∧ ∀ {t : ℕ} {l : ℝ} {x : Cell L H} {d : Site},
        b ≤ t → t ≤ B → 512*l ≤ t → ‖Z d‖ ≤ 8 → f.Matches (x+cellOf L H d) (Z d) t →
        TestsAt θ U x (if d ∈ S then cellOf L H d else 0) r l
          ((S.card:ℝ)*(Routing.fee t / 3)) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0,fun {_ _} _ _ {_ _} _ _ _ θ f _ => ⟨1,⟨one_mem _,fun {_ _} hw => by
      rw [one_apply_eq_self]; exact hw⟩,?_⟩⟩
    intro t l x d _ _ _ _ _ n v _ _ A ha
    simp [translate_zero θ ha.global]
  | @insert a S ha ih =>
    obtain ⟨i,hi⟩ := ih
    obtain ⟨j,hj⟩ := single hr hc a
    refine ⟨i+j,?_⟩
    intro L H _ _ b B hb hbB hf θ f hq
    obtain ⟨U,hU,hu⟩ := hi (by omega : i ≤ b) hbB hf θ f hq
    obtain ⟨V,hV,hv⟩ := hj (by omega : j ≤ b) hbB hf θ f hq
    refine ⟨V*U,⟨mul_mem hV.1 hU.1,fun {_ _} hw => by
      rw [mul_apply_eq_comp]; exact hV.2 (hU.2 hw)⟩,?_⟩
    intro t l x d hbt ht hl hd hm
    let y := if d ∈ S then cellOf L H d else 0
    have he : sep (x+cellOf L H d) (x+y) ≤ 8 := by
      by_cases he : d ∈ S
      · simp [y,he]
      · rw [show y = 0 from ite_eq_right he,add_zero,sep_symm]
        exact (sep_le (u:=d) (by abel)).trans hd
    have h₁ : TestsAt θ U x y r l ((S.card:ℝ)*(Routing.fee t/3)) := hu hbt ht hl hd hm
    have h₂ : TestsAt θ V (x+y) (if d = a then cellOf L H d else 0) r l (Routing.fee t/3) := hv hbt ht hl he hm
    have he' : (if d ∈ insert a S then cellOf L H d else 0) =
        y + (if d = a then cellOf L H d else 0) := by
      by_cases he : d = a
      · subst d; simp [y,ha]
      · simp [y,he]
    rw [he',card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact fun {_ _} hw => h₁.trans hU h₂ hw

def directions : Finset Site := {(0,1),(1,0),(1,1)}

theorem in_directions (u : Point) (hu : InBox 2 u) :
    coords u = 0 ∨ coords u ∈ directions := by
  rcases u with ⟨i,j⟩
  simp only [InBox] at hu
  obtain ⟨hi,hj⟩ := hu
  interval_cases i <;> interval_cases j <;> decide

theorem together (hr : 0 < r) (hc : 0 ≤ C) :
    ∃ m : ℕ, ∀ {L H : ℕ} [NeZero L] [NeZero H] {b B : ℕ}, m ≤ b → b ≤ B → Motion.Fits L H B →
      ∀ (θ : Twist) (f : Schedule L H), (∀ y, ‖f.q y‖ ≤ gaugeSize C b) →
      ∃ U, Respects θ U ∧ ∀ {t : ℕ} {l : ℝ} {x : Cell L H} {u : Point},
        b ≤ t → t ≤ B → 512*l ≤ t → InBox 2 u →
        f.Matches (x+cellOf L H (coords u)) (Z (coords u)) t →
        TestsAt θ U x (cellOf L H (coords u)) r l (Routing.fee t) := by
  obtain ⟨m,hm⟩ := batch hr hc directions
  refine ⟨m,?_⟩
  intro L H _ _ b B hb hbB hf θ f hq
  obtain ⟨U,hU,hu⟩ := hm hb hbB hf θ f hq
  refine ⟨U,hU,?_⟩
  intro t l x u hbt ht hl hi he
  have hi' := Motion.size_Z hi
  norm_num at hi'
  have hs : TestsAt θ U x (if coords u ∈ directions then cellOf L H (coords u) else 0) r l
      ((directions.card:ℝ)*(Routing.fee t/3)) := hu hbt ht hl hi' he
  rw [show directions.card = 3 from by decide,Nat.cast_ofNat,
    show 3*(Routing.fee t / 3) = Routing.fee t by ring] at hs
  have hg : (if coords u ∈ directions then cellOf L H (coords u) else 0) =
      cellOf L H (coords u) := by
    rcases in_directions _ hi with h|h <;> simp [h]
  rw [hg] at hs
  exact fun {_ _} hw => hs hw

end FCI.Bose.Canonical.Arc
