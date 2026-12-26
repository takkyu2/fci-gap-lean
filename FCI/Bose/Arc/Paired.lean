module

public import FCI.Bose.Arc.Reference

/-!
# Mixed differences of the two analysis frames and their duals
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical.Arc
open Box Matrix Windows _root_.FCI.Frame
variable {a : Site} {m b : Bool} {R r C : ℝ}
variable {e : Bool} {v : View a m R}
namespace View

def pane (b k : Bool) (v : View a m R) := cut (v.p.mask b (v.time k))
def part (b k : Bool) (v : View a m R) := v.p.basis a (v.time k) b

theorem cut_fast {L H : ℕ} [NeZero L] [NeZero H] {q : Mask L H}
    (hc : 0 ≤ C) (h : ∀ x, |q x| ≤ C) : Fast 1 C (cut q) := by
  intro i j
  by_cases e : i = j
  · subst j
    simpa [cut,Complex.norm_real,Real.norm_eq_abs,Box.decay,sep_self] using h i.1
  rw [cut,diagonal_apply_ne _ e,norm_zero]
  exact mul_nonneg hc (decay_pos ..).le

theorem pane_track (b : Bool) : Track false (pane b : Bool → ArrayM (View a m R)) := by
  refine ⟨fun k => .of_plain one_pos zero_le_one fun u =>
    cut_fast zero_le_one (u.safe.unit b _ (u.tick k)),?_⟩
  refine .of_fast speed_nn one_pos (by norm_num : (0:ℝ) ≤ 2) fun u => ?_
  let q := u.p.mask b (u.time true)
  let p := u.p.mask b (u.time false)
  have h : (pane b true-pane b false : ArrayM (View a m R)) u = cut (q-p) := by
    change cut q - cut p = _
    simp only [cut,← Matrix.diagonal_sub,Pi.sub_apply,Complex.ofReal_sub]
  rw [h]
  apply cut_fast (mul_nonneg (by norm_num) (speed_nn _))
  intro x
  exact (u.safe.lip b _ _ (u.tick true) (u.tick false) x).trans
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (abs_nonneg _)
      (le_add_of_nonneg_right u.safe.nn)) (by norm_num))

theorem part_track (b : Bool) : Track false (part b : Bool → ArrayM (View a m R)) := by
  cases b
  · exact .const plane_fast
  exact dressed_track

def record (ref : Bool) (k : Bool) (v : View a m R) :=
  if ref then v.p.pure a (v.time k) m else v.p.frame a (v.time k)
def layerMap (ref b k : Bool) (v : View a m R) := subLift (record ref k v) b
def gramMap (ref k : Bool) (v : View a m R) := metric v.p.t (record ref k v)
def dualMap (ref b k : Bool) (v : View a m R) :=
  subDrop (inverse v.p.t (record ref k v)) b

theorem block_track (b : Bool) : Track false (layerMap false b : Bool → ArrayM (View a m R)) := by
  have he : (layerMap false b : Bool → ArrayM (View a m R)) = pane b * part b := by
    funext k u
    exact frame_split _ _ _ _
  rw [he]
  exact (pane_track b).mul (part_track b)

theorem flat_track (b : Bool) : Track false (layerMap true b : Bool → ArrayM (View a m R)) := by
  have he : (layerMap true b : Bool → ArrayM (View a m R)) = if b=m then part b else 0 := by
    funext k u
    split
    next h => exact (pure_split _ _ _ _ _).trans (ite_eq_left h)
    next h => exact (pure_split _ _ _ _ _).trans (ite_eq_right h)
  rw [he]
  split
  · exact part_track b
  exact .zero _

theorem twin_layer (b : Bool) :
    Twin (layerMap false b : Bool → ArrayM (View a m R)) (layerMap true b) :=
  .localize (block_track _) (flat_track _) fun k u i j h =>
    inside_eq u.fits (u.tick k) b i j h

theorem gram_pair :
    Twin (gramMap false : Bool → ArrayM (View a m R)) (gramMap true) := by
  have h := ((twin_layer (a:=a) (m:=m) (R:=R) false).adj.mul (twin_layer false)).add
    ((twin_layer true).adj.mul (twin_layer true))
  have g := h.add (.same (Track.one.sub (Track.const (plane_fast (a:=a) (m:=m) (R:=R)))))
  have he (ref : Bool) : (gramMap ref : Bool → ArrayM (View a m R)) =
      (star (layerMap ref false : Bool → ArrayM (View a m R))*layerMap ref false +
       star (layerMap ref true : Bool → ArrayM (View a m R))*layerMap ref true) + (1 - fun _ => base) :=
    funext fun _ => funext fun _ => metric_split _ _
  rw [he,he]
  exact g

theorem gram_strong (ref : Bool) : Strong (gramMap ref : Bool → ArrayM (View a m R)) := by
  intro k u
  cases ref
  · exact (u.safe.line _ (u.tick k)).pos
  exact (u.safe.flat _ (u.tick k) m).pos

theorem twin_dual (b : Bool) :
    Twin (dualMap false b : Bool → ArrayM (View a m R)) (dualMap true b) :=
  (gram_pair.inv (gram_strong _) (gram_strong _)).mul (twin_layer b).adj

end View

end FCI.Bose.Canonical.Arc
