module

public import FCI.Bose.Arc.Paired

/-!
# Following the selected local probe in a partially displaced frame
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical.Arc
open Box MeasureTheory Hol
open _root_.FCI.Frame
open Matrix
variable {L H : ℕ} {t : Twist} {z w : ℂ}
open Fock (Orb Hopping)
variable {r C B s δ : ℝ} [NeZero L] [NeZero H]
variable {a : Site} {m b : Bool} {R : ℝ}
open Windows
variable {p : Plan L H} {d : ℝ} {i j : Index L H}
variable {X : Lift L H} {D : Drop L H} {b' : Bool}

def Plan.channel (p : Plan L H) (a : Site) (s : ℝ) (z : ℂ) (b : Bool) :=
  if b then p.wrapMat a s (fun t => veil L H t z) else veil L H p.t z

def Plan.receive (p : Plan L H) (a : Site) (s : ℝ) (z : ℂ) : Mono L H :=
  Matrix.of fun i => (p.channel a s z (p.mark i.1) * p.basis a s (p.mark i.1)) i

def Plan.probes (p : Plan L H) (a : Site) (s : ℝ) (z : ℂ) :=
  p.receive a s z * p.dual a s

def Plan.high (p : Plan L H) (a : Site) (s : ℝ) : Mat L H :=
  1 - p.frame a s * p.dual a s

namespace View

def select (A T : Bool → ArrayM (View a m R)) (k : Bool) (u : View a m R) :
    Mono u.L u.H := Matrix.of fun i => if u.p.mark i.1 then A k u i else T k u i

def tag (u : View a m R) : Mono u.L u.H := cut fun x => if u.p.mark x then 1 else 0

theorem tag_fast : Rapid false 1 (tag : ArrayM (View a m R)) := by
  refine .of_plain one_pos zero_le_one fun u => cut_fast zero_le_one ?_
  intro x
  split <;> norm_num

theorem selector {A T : Bool → ArrayM (View a m R)} (h : Track false A) (g : Track false T) :
    Track false (select A T) := by
  have he : select A T = (fun _ => tag) * (A-T) + T := by
    funext k u
    apply Matrix.ext
    intro i j
    rw [Pi.add_apply,Pi.add_apply,Pi.mul_apply,Pi.mul_apply,Pi.sub_apply,Pi.sub_apply,
      select,of_apply,Matrix.add_apply]
    rw [tag,cut,diagonal_mul,Matrix.sub_apply]
    split <;> simp
  rw [he]
  exact ((Track.const tag_fast).mul (h.sub g)).add g

def receive (k : Bool) (u : View a m R) := u.p.receive a (u.time k) u.z

def channel (b k : Bool) (u : View a m R) := u.p.channel a (u.time k) u.z b

theorem channel_track (b : Bool) : Track false (channel b : Bool → ArrayM (View a m R)) := by
  cases b
  · exact .const sitting_fast
  exact drifting_bound.1

theorem channel_calm : Calm (channel m : Bool → ArrayM (View a m R)) := by
  cases m
  · exact .const sitting_fast
  exact ⟨drifting_bound.1,drifting_bound.2⟩

theorem receive_track : Track false (receive : Bool → ArrayM (View a m R)) := by
  have he : (receive : Bool → ArrayM (View a m R)) =
      select (channel true * part true) (channel false * part false) := by
    funext k u
    ext i j : 1
    rw [receive,Plan.receive,of_apply,select,of_apply]
    cases u.p.mark i.1 <;> rfl
  rw [he]
  exact selector ((channel_track true).mul (part_track true))
    ((channel_track false).mul (part_track false))

theorem twin_receive :
    Twin (receive : Bool → ArrayM (View a m R)) (channel m * layerMap true m) := by
  refine .localize receive_track (channel_calm.main.mul (flat_track _)) ?_
  intro k u i j h
  rw [receive,Plan.receive,of_apply,u.fits.route _ h,Pi.mul_apply,Pi.mul_apply,
    layerMap,record,ite_eq_left rfl,pure_split,ite_eq_left rfl]
  rfl

end View

end FCI.Bose.Canonical.Arc
