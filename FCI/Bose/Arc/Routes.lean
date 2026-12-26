module

public import FCI.Bose.Arc.Interior
public import FCI.Guarded
public import FCI.Bose.Spin.HoleTest

/-!
# Transport of a whole family of normalized spin tests
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical.Arc
open Box Fock Flow Cooling Screen Routing
open _root_.FCI.Frame
open Box.Motion (Schedule place coords side Fits gaugeSize Quiet Palette Params)
set_option exponentiation.threshold 4096
variable {L H : ℕ} [NeZero L] [NeZero H] {θ : Twist}
variable {ι : Type} {s : Finset ι} {b B : ℕ} {x y : ι → Point} {c : Cell L H}

section
variable {r l : ℝ} {m n : ℕ} {w : Space L H}

/-- One unitary for a whole motion and all charges, positions and tests. -/
def Carries (θ : Twist) (c : Cell L H) (s : Finset ι) (x y : ι → Point)
    (r l ε : ℝ) (U : EndC L H) :=
  U ∈ _root_.unitary (EndC L H) ∧
  (∀ {n w}, w ∈ Bose.ground L H θ n → U w ∈ Bose.ground L H θ n) ∧
  ∀ i ∈ s, ∀ {n w}, w ∈ Bose.ground L H θ n → ‖w‖ = 1 → ∀ A : EndC L H,
    Spin.SqrtTail (place c (x i)) 0 r l 1 A →
    |‖A w‖^2 - ‖translate θ (place c (y i)-place c (x i)) A (U w)‖^2| ≤ ε

theorem Carries.refl (h : ∀ i ∈ s, x i = y i) :
    Carries θ c s x y r l 0 1 := by
  refine ⟨one_mem _,fun {_ w} hw => by rw [one_apply_eq_self]; exact hw,?_⟩
  intro i hi n w _ _ A ha
  rw [← h i hi,sub_self,translate_zero θ ha.global,one_apply_eq_self,sub_self,abs_zero]

theorem Carries.trans {a b : ℝ} {U V : EndC L H} {z : ι → Point}
    (h : Carries θ c s x y r l a U) (k : Carries θ c s y z r l b V) :
    Carries θ c s x z r l (a+b) (V*U) := by
  refine ⟨mul_mem k.1 h.1,fun {_ w} hw => by
      rw [mul_apply_eq_comp]; exact k.2.1 (h.2.1 hw),?_⟩
  intro i hi n w hw hn A ha
  let u := place c (y i)-place c (x i)
  have ht : Spin.SqrtTail (place c (y i)) 0 r l 1 (translate θ u A) := by
    have hm := shift_tail (represents θ u) ha
    rwa [show place c (x i)+u = place c (y i) by unfold u; abel] at hm
  have he := k.2.2 i hi (h.2.1 hw) ((unit_vec h.1 _).trans hn) _ ht
  rw [translate_add θ _ _ ha.global,show u+(place c (z i)-place c (y i)) =
    place c (z i)-place c (x i) by unfold u; abel] at he
  rw [mul_apply_eq_comp]
  exact (abs_sub_le _ _ _).trans (add_le_add (h.2.2 i hi hw hn A ha) he)

def Ready (L H : ℕ) [NeZero L] [NeZero H] (θ : Twist) (B m : ℕ) (r : ℝ) :=
  ∀ {ι : Type} {s : Finset ι} {x y : ι → Point} {b : ℕ} {l : ℝ},
    m ≤ b → b ≤ B → 512*l ≤ b → (∀ i ∈ s, InBox (side B) (y i)) → Tick b s x y →
    ∀ c : Cell L H, ∃ U : EndC L H, Carries θ c s x y r l (Routing.fee b) U

theorem Ready.walk {p : List ℕ} (h : Ready L H θ B m r) (hw : Walk s p x y)
    (hs : ∀ b ∈ p, m ≤ b ∧ b ≤ B ∧ 512*l ≤ b)
    (hy : ∀ i ∈ s, InBox (side B) (y i)) (c : Cell L H) :
    ∃ U : EndC L H, Carries θ c s x y r l (spend p) U := by
  induction hw with
  | nil he => exact ⟨_,Carries.refl he⟩
  | @cons x y z b p step rest ih =>
    obtain ⟨hm,hb,hl⟩ := hs b (by simp)
    obtain ⟨U,hu⟩ := h hm hb hl (fun i hi => (hy i hi).mono (rest.mono i hi)) step c
    obtain ⟨V,hv⟩ := ih (fun k hk => hs k (by simp [hk])) hy
    rw [show spend (b::p) = Routing.fee b + spend p by simp [spend]]
    exact ⟨_,hu.trans hv⟩
end

section
variable {r l C : ℝ} {m : ℕ} {P : Params} {f : Schedule L H}

def Still (θ : Twist) (x : Cell L H) (r l ε : ℝ) (U : EndC L H) :=
  ∀ {n w}, w ∈ Bose.ground L H θ n → ‖w‖ = 1 → ∀ A : EndC L H,
    Spin.SqrtTail x 0 r l 1 A → |‖A w‖^2 - ‖A (U w)‖^2| ≤ ε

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
end

section
variable {r l ε δ : ℝ} {m W : ℕ} {p : List ℕ}

def Remote (B : ℕ) (s : Finset ι) (y : ι → Point) (q : Point) :=
  InBox (side B) q ∧ ∀ i ∈ s, ∀ a ≤ y i, ¬Routing.Near (2*B^2) a q

theorem Guarded.walk (h : Guarded L H θ B m r) (hw : Walk s p x y)
    (hs : ∀ b ∈ p, m ≤ b ∧ b ≤ B ∧ 512*l ≤ b ∧ Routing.fee B ≤ Routing.fee b*δ)
    (hy : ∀ i ∈ s, InBox (side B) (y i)) (c : Cell L H) :
    ∃ U : EndC L H, Carries θ c s x y r l (spend p) U ∧
      ∀ q, Remote B s y q → Still θ (place c q) r l (spend p*δ) U := by
  induction hw with
  | nil he =>
    refine ⟨_,Carries.refl he,?_⟩
    intro q _ n w _ _ A _
    simp [spend]
  | @cons x y z b p step rest ih =>
    obtain ⟨hm,hb,hl,hf⟩ := hs b (by simp)
    obtain ⟨U,hu,ha⟩ := h hm hb hl (fun i hi => (hy i hi).mono (rest.mono i hi)) step c
    obtain ⟨V,hv,hb'⟩ := ih (fun k hk => hs k (by simp [hk])) hy
    rw [show spend (b::p) = Routing.fee b + spend p by simp [spend]]
    refine ⟨_,hu.trans hv,?_⟩
    intro q hq n w hw hn A ht
    have h₁ := ha q hq.1 (fun i hi => hq.2 i hi _ (rest.mono i hi)) hw hn A ht
    have h₂ := hb' q hq (hu.2.1 hw) ((unit_vec hu.1 _).trans hn) A ht
    rw [mul_apply_eq_comp,add_mul]
    exact (abs_sub_le ..).trans (add_le_add (h₁.trans hf) h₂)
end

end FCI.Bose.Canonical.Arc
