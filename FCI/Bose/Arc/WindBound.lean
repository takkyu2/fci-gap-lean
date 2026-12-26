module

public import FCI.Bose.Arc.Winding

/-!
# Summable winding variations at a speed independent of the box
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical.Arc
open Box Matrix Windows Harmonic _root_.FCI.Frame
variable {a : Site} {m b : Bool} {R r C : ℝ}
variable {v : View a m R} {x y : Pix v} {z : Site} {s d : ℝ}

def tariff (a : Site) (r : ℝ) := 4 + (16/r)*‖Z a‖

theorem tariff_nn (a : Site) (hr : 0 < r) : 0 ≤ tariff a r := by unfold tariff; positivity

theorem pay_winding (hr : 0 < r) {B n l : ℝ} (hb : 0 ≤ B) (hn : 0 ≤ n) (hl : l ≤ 4*n) :
    2*(2*B+4*n*‖Z a‖) ≤ tariff a r * (1+B) * exp (-(r/8)*l) * exp (r*n) := by
  rw [mul_assoc _ (exp _),← exp_add]
  have hd : r/2*n ≤ -(r/8)*l + r*n := by
    linarith only [mul_le_mul_of_nonneg_left hl hr.le]
  have he := (add_one_le_exp _).trans (exp_le_exp.mpr hd)
  have ht : 1 ≤ exp (-(r/8)*l + r*n) := by linarith [mul_nonneg hr.le hn]
  have hk : n*8 ≤ (16/r)*exp (-(r/8)*l + r*n) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hr]
    linarith only [he]
  have hm := mul_le_mul_of_nonneg_right ht hb
  have hv := mul_le_mul_of_nonneg_right hk (norm_nonneg (Z a))
  have hq := mul_nonneg (mul_nonneg (show 0 ≤ (16/r)*‖Z a‖ by positivity) hb)
    (exp_pos (-(r/8)*l + r*n)).le
  unfold tariff
  linarith only [ht,hm,hv,hq]

namespace View

theorem wind_bound (v : View a m R) (hr : 0 < r) (x y : Pix v) (z : Site) :
    ‖Complex.exp (v.time true*v.tune x y z) - Complex.exp (v.time false*v.tune x y z)‖ *
        ‖lump v.L v.H v.p.t (-loc x+loc y+-z)‖ ≤
      tariff a r * speed v * exp (-(r/8)*reach m v x y) * Harmonic.weight r z := by
  have ha := tariff_nn a hr
  have ht := speed_nn v
  have hw := Harmonic.weight_pos r z
  rw [lump_norm]
  split
  next hz =>
    rw [mul_one]
    rw [map_add,map_add,map_neg,cellOf_loc,cellOf_loc,map_neg,← sub_eq_add_neg,
      sub_eq_zero] at hz
    by_cases e : v.tune x y z = 0
    · rw [e,mul_zero,mul_zero,sub_self,norm_zero]; positivity
    have hp := v.reach_winding x y z (by rw [← hz]; abel) e
    have he (k : Bool) : ((v.time k:ℂ)*v.tune x y z).re ≤ 0 := by
      simp [Complex.mul_re,tune_real]
    apply (half_drift (he true) (he false)).trans
    rw [← sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (v.tune_size x y z) (abs_nonneg _)) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    have hb := pay_winding (a:=a) hr v.safe.nn (Nat.cast_nonneg _) hp
    change _ ≤ tariff a r * ((1+v.B)*|v.time true-v.time false|) * _ *
      exp (r*Harmonic.radius z)
    convert mul_le_mul_of_nonneg_left hb (abs_nonneg (v.time true-v.time false)) using 1 <;> ring
  next => rw [mul_zero]; positivity

theorem wound_diff (v : View a m R) (hr : 0 < r) {f : Twist → ℂ} (h : Budget r C f)
    (x y : Pix v) :
    ‖v.wound (v.time true) f x y - v.wound (v.time false) f x y‖ ≤
      tariff a r*C * speed v * exp (-(r/8)*reach m v x y) := by
  obtain ⟨A,hA,hc⟩ := h
  have ht := (wound_series hA v (v.time true) x y).sub (wound_series hA v (v.time false) x y)
  rw [← ht.tsum_eq]
  apply (norm_tsum_le_tsum_norm ht.summable.norm).trans
  rw [show tariff a r*C*speed v*exp (-(r/8)*reach m v x y) =
      tariff a r*speed v*exp (-(r/8)*reach m v x y)*C by ring]
  apply le_trans _ (mul_le_mul_of_nonneg_left hc
    (mul_nonneg (mul_nonneg (tariff_nn a hr) (speed_nn v)) (exp_pos _).le))
  rw [Harmonic.mass,← tsum_mul_left]
  apply ht.summable.norm.tsum_le_tsum _ (hA.finite.mul_left _)
  intro z
  simp only [← sub_mul,norm_mul,Harmonic.cost,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (v.wind_bound hr x y z) (norm_nonneg _)

end View

end FCI.Bose.Canonical.Arc
