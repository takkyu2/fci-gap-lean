module

public import FCI.Bose.Arc.WindBound

/-!
# Summing the phase-compensated projection and the local contact probe
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical.Arc
open Box Matrix Windows Harmonic _root_.FCI.Frame
variable {a : Site} {m b : Bool} {R r C : ℝ}
variable {v : View a m R} {x y : Pix v} {z : Site} {s d : ℝ}

def veil (L H : ℕ) (t : Twist) (z : ℂ) : Mono L H :=
  Matrix.of fun i j => Pour.beam t i.1 j z

def Plan.twisted {L H : ℕ} (p : Plan L H) (a : Site) (s : ℝ) :=
  Motion.angle L H p.t (s * Z a)

def Plan.wrapMat {L H : ℕ} (p : Plan L H) (a : Site) (s : ℝ) (f : Twist → Mono L H) :=
  phaseMat (p.light a s) * f (p.twisted a s) * (phaseMat (p.light a s))ᴴ

namespace View

def gauged (f : ∀ u : View a m R, Twist → Mono u.L u.H) (k : Bool) (u : View a m R) :=
  u.p.wrapMat a (u.time k) (f u)

theorem gauge_entry {f : ∀ u : View a m R, Twist → Mono u.L u.H} (v : View a m R)
    (k : Bool) (i j : Ix v) {F : Twist → ℂ}
    (h : ∀ t, f v t i j = Box.entry t F i.1 j.1) :
    gauged f k v i j = v.wound (v.time k) F i.1 j.1 := by
  rw [gauged,Plan.wrapMat,phaseMat,diagonal_conjTranspose,mul_diagonal,diagonal_mul,h]
  rfl

theorem gauge_bound {f : ∀ u : View a m R, Twist → Mono u.L u.H}
    (hr : 0 < r) (hc : 0 ≤ C)
    (h : ∀ (u : View a m R) (i j : Ix u), ∃ F, Budget r C F ∧
      ∀ t, f u t i j = Box.entry t F i.1 j.1) :
    Track false (gauged f) ∧ Rapid m speed (gauged f true-gauged f false) := by
  have he : Rapid m speed (gauged f true-gauged f false) := by
    refine ⟨speed_nn,r/8,by positivity,_,mul_nonneg (tariff_nn a hr) hc,fun u i j => ?_⟩
    obtain ⟨F,hF,hg⟩ := h u i j
    rw [Pi.sub_apply,Matrix.sub_apply,gauge_entry (f:=f) _ _ _ _ hg,
      gauge_entry (f:=f) _ _ _ _ hg]
    exact u.wound_diff hr hF i.1 j.1
  refine ⟨⟨fun k => .of_plain (half_pos hr) hc fun u i j => ?_,he.relax⟩,he⟩
  obtain ⟨F,hF,hg⟩ := h u i j
  rw [gauge_entry (f:=f) _ _ _ _ hg,wound,norm_mul,norm_mul,RCLike.norm_conj,
    phase_unit u.safe.imag,phase_unit u.safe.imag,mul_one,one_mul,mul_comm C]
  exact entry_decay hr.le hF _ _ _

def screen (k : Bool) (u : View a m R) :=
  u.p.wrapMat a (u.time k) (Bose.plane u.L u.H)

theorem screen_bound :
    Track false (screen : Bool → ArrayM (View a m R)) ∧
    Rapid m speed ((screen true : ArrayM (View a m R))-screen false) := by
  obtain ⟨r,hr⟩ := some_decay
  have hp (i j : Fin 2) : Local r (fun t => band t.1 t.2 i j) := by
    simp only [band,Matrix.smul_apply,smul_eq_mul]
    have hg := period_budget hr.cap (le_refl ‖subsite i‖) j
    exact hr.inv.locality.mul hr.pos.le ((Local.const _ _).mul hr.pos.le hg.locality)
  choose K hK using fun i j => (hp i j).budget
  have hn (i j) := (hK i j).nn
  refine gauge_bound (f:=fun u : View a m R => Bose.plane u.L u.H) hr.pos
    (show 0 ≤ ∑ i, ∑ j, K i j from sum_nonneg fun _ _ => sum_nonneg fun _ _ => hn _ _)
    fun u i j => ?_
  have hu : K i.2 j.2 ≤ ∑ a, ∑ b, K a b :=
    (single_le_sum (f:=K i.2) (fun _ _ => hn _ _) (mem_univ _)).trans
      (single_le_sum (f:=fun a => ∑ b, K a b) (fun _ _ => sum_nonneg fun _ _ => hn _ _)
        (mem_univ _))
  exact ⟨_,(hK i.2 j.2).mono hu,fun t => fold_entry t band i.1 j.1 i.2 j.2⟩

def drifting (k : Bool) (u : View a m R) :=
  u.p.wrapMat a (u.time k) (fun t => veil u.L u.H t u.z)

theorem drifting_bound :
    Track false (drifting : Bool → ArrayM (View a m R)) ∧
    Rapid m speed ((drifting true : ArrayM (View a m R))-drifting false) := by
  obtain ⟨r,hr⟩ := some_decay
  obtain ⟨C,hc,h⟩ := hr.profile R
  exact gauge_bound (f:=fun (u : View a m R) t => veil u.L u.H t u.z) hr.pos hc
    fun u i j => ⟨_,h j.2 _ u.disk,fun _ => rfl⟩

def sitting (u : View a m R) := veil u.L u.H u.p.t u.z

theorem sitting_fast : Rapid false 1 (sitting : ArrayM (View a m R)) := by
  obtain ⟨r,h⟩ := some_decay
  obtain ⟨C,hc,hf⟩ := Pour.beam_root h R
  exact .of_plain (half_pos h.pos) hc fun u i j => hf u.p.t i.1 _ u.disk j

end View

end FCI.Bose.Canonical.Arc
