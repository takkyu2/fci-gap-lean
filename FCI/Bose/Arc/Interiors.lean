module

public import FCI.Bose.Arc.SelectorRows

/-!
# Physical high and probe blocks in a protected window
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

def shadow (k : Bool) (u : View a m R) := u.p.shield a (u.time k) m

theorem shadow_calm : Calm (shadow : Bool → ArrayM (View a m R)) := by
  cases m
  · exact .const plane_fast
  exact ⟨screen_bound.1,screen_bound.2⟩

theorem ref_calm (b d : Bool) :
    Calm ((layerMap true b : Bool → ArrayM (View a m R)) * dualMap true d) := by
  have he : (layerMap true b : Bool → ArrayM (View a m R)) * dualMap true d =
      if b=m ∧ d=m then shadow else 0 := by
    funext k u
    have hh := u.safe.ref_block (u.tick k) m b d
    split
    next h => rw [ite_eq_left h] at hh; exact hh
    next h => rw [ite_eq_right h] at hh; exact hh
  rw [he]
  split
  · exact shadow_calm
  exact .zero

theorem proj_calm (b d : Bool) :
    Calm ((layerMap false b : Bool → ArrayM (View a m R)) * dualMap false d) :=
  (ref_calm b d).perturb ((twin_layer _).mul (twin_dual _))

def bandBlock (b d k : Bool) (u : View a m R) := tileMat (u.p.high a (u.time k)) b d
def rows (b k : Bool) (u : View a m R) := subDrop (u.p.probes a (u.time k) u.z) b

theorem band_calm (b d : Bool) :
    Calm (bandBlock b d : Bool → ArrayM (View a m R)) := by
  let T : ArrayM (View a m R) := fun _ => tileMat 1 b d
  have ht : Rapid false 1 T := by
    refine .of_plain one_pos zero_le_one fun u i j => ?_
    change ‖(1 : Mat u.L u.H) (b,i) (d,j)‖ ≤ _
    rw [Matrix.one_apply]
    split
    next h =>
      have e : i=j := (Prod.mk.inj h).2
      subst j; simp [Box.decay,sep_self]
    next => rw [norm_zero,one_mul]; exact (decay_pos ..).le
  exact (Calm.const ht).sub (proj_calm b d)

theorem rows_calm (b : Bool) : Calm (rows b : Bool → ArrayM (View a m R)) := by
  have ht := (channel_calm (a:=a) (m:=m) (R:=R)).mul (ref_calm m b)
  rw [← mul_assoc] at ht
  exact ht.perturb (twin_receive.mul (twin_dual _))

end View

end FCI.Bose.Canonical.Arc
