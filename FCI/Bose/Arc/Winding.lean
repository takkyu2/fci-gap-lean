module

public import FCI.Bose.Arc.Dressed
public import FCI.SeamLipschitz

/-!
# Paired winding phases: no linear loss in the torus dimensions
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical.Arc
open Box Matrix Windows Harmonic _root_.FCI.Frame
variable {a : Site} {m b : Bool} {R r C : ℝ}
variable {v : View a m R} {x y : Pix v} {z : Site} {s d : ℝ}

namespace View

def tune (v : View a m R) (x y : Pix v) (z : Site) :=
  v.p.bias x - v.p.bias y + skew (Z z) (Z a)

def wound (v : View a m R) (s : ℝ) (f : Twist → ℂ) (x y : Pix v) :=
  phaseAt a v.p.bias s x * Box.entry (Motion.angle v.L v.H v.p.t (s*Z a)) f x y *
    conj (phaseAt a v.p.bias s y)

theorem tune_real (v : View a m R) (x y : Pix v) (z : Site) :
    (v.tune x y z).re = 0 := by simp [tune,v.safe.imag,skew_real]

theorem tune_size (v : View a m R) (x y : Pix v) (z : Site) :
    ‖v.tune x y z‖ ≤ 2*v.B + 4*(Harmonic.radius z:ℝ)*‖Z a‖ := by
  apply (norm_add_le ..).trans
  have hx := v.safe.bias x
  have hy := v.safe.bias y
  linarith only [hx,hy,norm_sub_le (v.p.bias x) (v.p.bias y),skew_bound (Z z) (Z a),
    mul_le_mul_of_nonneg_right (norm_radius z) (norm_nonneg (Z a))]

theorem tune_phase (v : View a m R) (x y : Pix v) (z : Site) (s : ℝ) :
    phaseAt a v.p.bias s x *
    lump v.L v.H (Motion.angle v.L v.H v.p.t (s*Z a)) (-loc x+loc y+-z) *
    conj (phaseAt a v.p.bias s y) =
    Complex.exp (s * v.tune x y z) * lump v.L v.H v.p.t (-loc x+loc y+-z) := by
  have hu := phase_unit v.safe.imag a s y
  have hj : conj (phaseAt a v.p.bias s y) = (phaseAt a v.p.bias s y)⁻¹ :=
    (Complex.inv_eq_conj hu).symm
  rw [hj,Motion.lump_move,← mul_assoc,mul_right_comm,phaseAt,phaseAt,← Complex.exp_neg,
    ← Complex.exp_add,← Complex.exp_add,tune,skew_smul,Z_neg,Z_add,Z_neg,Z_add,Z_neg]
  simp only [skew,map_neg,map_add]
  congr 2
  ring

theorem wound_series {f : Twist → ℂ} {A : Site → ℂ} (h : Expands r f A)
    (v : View a m R) (s : ℝ) (x y : Pix v) :
    HasSum (fun z => (Complex.exp (s*v.tune x y z) *
      lump v.L v.H v.p.t (-loc x+loc y+-z))*A z) (v.wound s f x y) := by
  have he := ((entry_series (L:=v.L) (H:=v.H) h (Motion.angle v.L v.H v.p.t (s*Z a)) x y).mul_left
    (phaseAt a v.p.bias s x)).mul_right (conj (phaseAt a v.p.bias s y))
  refine he.congr_fun ?_
  intro z
  rw [← tune_phase]; ring

theorem reach_winding (v : View a m R) (x y : Pix v) (z : Site)
    (hz : cellOf v.L v.H z = y-x) (he : v.tune x y z ≠ 0) :
    reach m v x y ≤ 4 * (Harmonic.radius z:ℝ) := by
  have h₁ := sep_le (x:=x) (y:=y) (u:=z) hz
  have h₂ := norm_radius z
  unfold reach
  split
  next hm =>
    have hd : depth v x ≤ ‖Z z‖ := by
      refine max_le ?_ (norm_nonneg _)
      by_contra! e
      have hh := v.fits.slope hm x z (by change ‖Z z‖ < v.l - sep v.c x at e; linarith)
      rw [hz,add_sub_cancel] at hh
      apply he
      unfold tune
      rw [← hh]; abel
    have ht := depth_le v y x
    rw [sep_symm] at ht
    exact max_le (by linarith) (max_le (by linarith) (by linarith))
  next => linarith

end View

end FCI.Bose.Canonical.Arc
