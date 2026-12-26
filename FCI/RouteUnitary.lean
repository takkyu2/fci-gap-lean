module

public import FCI.StepBudget
public import FCI.ShellTest

/-!
# Simultaneous transport on every physical hole sector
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

variable {θ} {r l : ℝ} {m n : ℕ} {w : Space L H}

/-- One unitary for a whole motion and all charges, positions and tests. -/
def Carries (θ : Twist) (c : Cell L H) (s : Finset ι) (x y : ι → Point)
    (r l ε : ℝ) (U : EndC L H) :=
  U ∈ _root_.unitary (EndC L H) ∧
  (∀ {n w}, w ∈ ground L H θ n → U w ∈ ground L H θ n) ∧
  ∀ i ∈ s, ∀ {n w}, w ∈ ground L H θ n → ‖w‖ = 1 → ∀ A : EndC L H,
    SqrtTail (place c (x i)) 0 r l 1 A →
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
  have ht : SqrtTail (place c (y i)) 0 r l 1 (translate θ u A) := by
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

end Motion
end FCI.Box
