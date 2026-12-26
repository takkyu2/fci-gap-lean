module

public import FCI.Bose.Arc.Allowance
public import FCI.TimeFilter

/-!
# Direction-selective transport with the same unitary for all buffer sizes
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

def Respects (θ : Twist) (U : EndC L H) :=
  U ∈ unitary (EndC L H) ∧ ∀ {n w}, w ∈ Bose.ground L H θ n → U w ∈ Bose.ground L H θ n

def TestsAt (θ : Twist) (U : EndC L H) (x u : Cell L H) (r l ε : ℝ) :=
  ∀ {n w}, w ∈ Bose.ground L H θ n → ‖w‖ = 1 → ∀ A : EndC L H,
    Spin.SqrtTail x 0 r l 1 A →
    |‖A w‖^2 - ‖translate θ u A (U w)‖^2| ≤ ε

theorem TestsAt.trans {U V : EndC L H} {ε η : ℝ} {y : Cell L H}
    (hg : Respects θ U) (h : TestsAt θ U x u r l ε) (g : TestsAt θ V (x+u) y r l η) :
    TestsAt θ (V*U) x (u+y) r l (ε+η) := by
  intro n w hw hn A ha
  have hi := g (hg.2 hw) ((unit_vec hg.1 _).trans hn) _ (shift_tail (represents θ u) ha)
  change |‖translate θ u A (U w)‖^2 - ‖translate θ y (translate θ u A) (V (U w))‖^2| ≤ η at hi
  rw [translate_add θ _ _ ha.global] at hi
  rw [mul_apply_eq_comp]
  exact (abs_sub_le ..).trans (add_le_add (h hw hn A ha) hi)

def Single (a : Site) (r C : ℝ) (m : ℕ) :=
  ∀ {L H : ℕ} [NeZero L] [NeZero H] {b B : ℕ}, m ≤ b → b ≤ B → Motion.Fits L H B →
    ∀ (θ : Twist) (f : Schedule L H), (∀ y, ‖f.q y‖ ≤ gaugeSize C b) →
    ∃ U, Respects θ U ∧ ∀ {t : ℕ} {l : ℝ} {z x : Cell L H} {d : Site},
      b ≤ t → t ≤ B → 512*l ≤ t → sep z x ≤ 8 → f.Matches z (Z d) t →
      TestsAt θ U x (if d = a then cellOf L H d else 0) r l (Routing.fee t / 3)

theorem single (hr : 0 < r) (hc : 0 ≤ C) (a : Site) : ∃ m, Single a r C m := by
  classical
  obtain ⟨P⟩ := controls ‖Bose.pos a‖
  obtain ⟨δ,hd,hc',hu⟩ := design_width P a
  obtain ⟨k⟩ := books a
  obtain ⟨w⟩ := Filtering.window_exists (by norm_num : (0:ℝ) < 1/50)
  obtain ⟨j,hj⟩ := k.allowance w hr C
  obtain ⟨i,hi,hi'⟩ := margin a hd
  refine ⟨P.side+i+j,?_⟩
  intro L H _ _ b B hb hbB hf θ f hq
  let mark : Cell L H → Bool := fun x => decide (f.vel x = Z a)
  obtain ⟨_,_,hl,hh⟩ := sides hf hbB
  have ho := P.design (by omega : P.side ≤ L) (by omega : P.side ≤ H)
    (a:=a) le_rfl hd hc' hu θ mark hq
  obtain ⟨U,hU⟩ := k.across w ho.toSafe
  obtain ⟨T,hT⟩ := ho.back hU
  refine ⟨T,⟨hT.1,fun {_ _} hx => (hT.2 hx).1⟩,?_⟩
  intro t l z x d hbt ht hlt hx hm
  obtain ⟨hl',hh',_⟩ := sides hf ht
  obtain ⟨hw,ha⟩ := hi' t (by omega)
  let e := decide (d = a)
  have he (y : Cell L H) (hy : sep z y ≤ (t:ℝ)^2) : mark y = e := by
    simp [mark,(hm y hy).1,Z_injective.eq_iff,e]
  have hg : Inside a (design θ δ a mark f.q) e x (((t:ℝ)/2)^2) := by
    apply deep hl' hh' hd hw ha he _ hx
    intro h y hy
    have hd' : d = a := of_decide_eq_true h
    rw [← hd']
    exact (hm y hy).2
  have hd' : (if d = a then cellOf L H d else 0) = jump a e := by
    by_cases hd' : d = a <;> simp [e,jump,hd']
  rw [hd']
  intro n v hv hn A hA
  have ht' : (8:ℝ) ≤ t := by exact_mod_cast (show 8 ≤ t by omega)
  have hs := ho.signal hU hT hg (by linarith) (by linarith) hv hn hA
  refine hs.trans (le_trans ?_ (hj t (by omega)))
  have hB : gaugeSize C b ≤ gaugeSize C t := by unfold gaugeSize; gcongr
  have hk := k.expense_nn w
  have hp := attenuation_pos (k.slope w) ((t:ℝ)/2)
  unfold Book.fee
  gcongr

end FCI.Bose.Canonical.Arc
