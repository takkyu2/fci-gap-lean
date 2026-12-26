module

public import FCI.Bose.Arc.Plans
public import FCI.Bose.Arc.Pairing

/-!
# A Lipschitz rotation separating a labelled patch from the static sheet
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical.Arc
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H : ℕ} [NeZero L] [NeZero H] {c x y : Cell L H} {a : Site}
variable {mark : Cell L H → Bool} {m : Bool} {δ R s t l : ℝ}

def angle (δ : ℝ) (mark : Cell L H → Bool) (x : Cell L H) : ℝ :=
  univ.inf' univ_nonempty (fun y => if mark y then π/2 else δ * sep x y)

theorem angle_le (δ : ℝ) (mark : Cell L H → Bool) (x y : Cell L H) :
    angle δ mark x ≤ if mark y then π/2 else δ * sep x y :=
  inf'_le _ (mem_univ y)

theorem angle_lip (hd : 0 < δ) (mark : Cell L H → Bool) (x y : Cell L H) :
    |angle δ mark x-angle δ mark y| ≤ δ * sep x y := by
  have h (i j : Cell L H) : angle δ mark i - angle δ mark j ≤ δ * sep i j := by
    rw [sub_le_comm]
    refine le_inf' _ _ fun z _ => ?_
    have hp := angle_le δ mark i z
    cases e : mark z <;> simp only [e,Bool.false_eq_true,↓reduceIte] at hp ⊢
    · linarith only [hp,mul_le_mul_of_nonneg_left (sep_tri i j z) hd.le]
    · linarith only [hp,mul_nonneg hd.le (sep_nn i j)]
  exact abs_sub_le_iff.mpr ⟨h x y, by rw [sep_symm]; exact h y x⟩

theorem angle_off (hd : 0 < δ) (hx : mark x = false) : angle δ mark x = 0 := by
  refine le_antisymm (by simpa only [hx,Bool.false_eq_true,↓reduceIte,sep_self,mul_zero] using angle_le δ mark x x) (le_inf' _ _ fun y _ => ?_)
  split
  · positivity
  · exact mul_nonneg hd.le (sep_nn _ _)

theorem angle_on (hd : 0 < δ) (hr : π/2 ≤ δ*R)
    (hx : ∀ y, sep x y ≤ R → mark y = true) : angle δ mark x = π/2 := by
  have hR : 0 ≤ R := nonneg_of_mul_nonneg_right (by linarith [pi_pos] : 0 ≤ δ*R) hd
  refine le_antisymm (by simpa only [hx x (by rwa [sep_self]),↓reduceIte] using angle_le δ mark x x) (le_inf' _ _ fun y _ => ?_)
  split
  · exact le_rfl
  · exact hr.trans (mul_le_mul_of_nonneg_left (le_of_not_ge fun he => by
      exact ‹¬mark y = true› (hx y he)) hd.le)

def curtains (δ : ℝ) (mark : Cell L H → Bool) (a : Site) (b : Bool) (s : ℝ) (x : Cell L H) :=
  if b then sin (angle δ mark x) else
    (1-s)*cos (angle δ mark x) + s*cos (angle δ mark (x-cellOf L H a))

theorem curtains_first (δ : ℝ) (mark : Cell L H → Bool) (a : Site) :
    PairWeights (curtains δ mark a false 0) (curtains δ mark a true 0) 0 := by
  intro x
  simp [curtains,cos_sq_add_sin_sq]

theorem curtains_last (δ : ℝ) (mark : Cell L H → Bool) (a : Site) :
    PairWeights (curtains δ mark a false 1) (curtains δ mark a true 1) (cellOf L H a) := by
  intro x
  simp [curtains,cos_sq_add_sin_sq]

theorem curtains_lip (δ : ℝ) (mark : Cell L H → Bool) (a : Site)
    (b : Bool) (s t : ℝ) (x : Cell L H) :
    |curtains δ mark a b s x - curtains δ mark a b t x| ≤ 2*|s-t| := by
  cases b
  · let u := angle δ mark x
    let v := angle δ mark (x-cellOf L H a)
    change |(1-s)*cos u+s*cos v-((1-t)*cos u+t*cos v)| ≤ _
    rw [show (1-s)*cos u+s*cos v-((1-t)*cos u+t*cos v) = (cos v-cos u)*(s-t) by ring,abs_mul]
    exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (by
      linarith only [abs_cos_le_one v,abs_cos_le_one u])) (abs_nonneg _)
  · simp only [curtains,↓reduceIte,sub_self,abs_zero]
    positivity

end FCI.Bose.Canonical.Arc
