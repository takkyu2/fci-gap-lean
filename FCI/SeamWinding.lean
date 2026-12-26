module

public import FCI.SeamLipschitz

/-!
# A volume-explicit seam estimate which survives taking a derivative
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

variable {x : Cell L H} {m r C : ℝ} (s : ℝ)

def toll (L H : ℕ) (s r m : ℝ) := |s| * extent L H * exp (-(r/4)*m)

omit [NeZero L] [NeZero H] in
theorem toll_nn : 0 ≤ toll L H s r m :=
  mul_nonneg (mul_nonneg (abs_nonneg _) extent_pos.le) (exp_pos _).le

theorem winding_rate (hx : Mesh.Clear x m) (hr : 0 < r) (y : Cell L H) (a : Site) :
    ‖lump L H (angle L H θ (s*v)) (-loc x+loc y+-a) - lump L H θ (-loc x+loc y+-a)‖ ≤
      toll L H s r m * strain v r * decay (r/8) x y * weight r a := by
  have hn := mul_nonneg (mul_nonneg (mul_nonneg (toll_nn (L := L) (H := H) (r := r)
    (m := m) s) (strain_nn v hr.le)) (decay_pos (r/8) x y).le) (weight_pos r a).le
  rw [lump_move,← sub_one_mul,norm_mul,lump_norm]
  split
  next h =>
    rw [mul_one]
    rw [map_add,map_add,map_neg,cellOf_loc,cellOf_loc,map_neg,← sub_eq_add_neg,
      sub_eq_zero] at h
    have hy : cellOf L H a = y-x := by rw [← h]; abel
    by_cases ha : (Harmonic.radius a:ℝ) ≤ m
    · have hu := hx.loc_add a (le_trans (Nat.cast_le.mpr (Nat.le_add_right ..)) ha)
        (le_trans (Nat.cast_le.mpr (Nat.le_add_left ..)) ha)
      rw [hy,add_sub_cancel] at hu
      rw [show -loc x+loc y+-a = 0 by rw [hu]; abel]
      simpa [skew] using hn
    have hd := (sep_le (x := x) (y := y) hy).trans (norm_radius a)
    have hw : exp (r/2*(Harmonic.radius a:ℝ)) ≤ exp (-(r/4)*m)*decay (r/8) x y * weight r a := by
      rw [decay,Harmonic.weight,← exp_add,← exp_add,exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_left hd hr.le,mul_le_mul_of_nonneg_left (not_le.mp ha).le hr.le]
    have he := (mul_le_mul_of_nonneg_left (norm_drift x y a) (by norm_num : (0:ℝ) ≤ 4)).trans
      ((drift_weight hr (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_left hw
        (by have : 0 < extent L H := extent_pos; positivity)))
    refine (exp_drift (by rw [skew_eq]; simp)).trans ((mul_le_mul_of_nonneg_left
      (skew_bound ..) (by norm_num : (0:ℝ) ≤ 2)).trans ?_)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact le_trans (by ring_nf; exact le_rfl)
      ((mul_le_mul_of_nonneg_right he (show 0 ≤ |s| * ‖v‖ by positivity)).trans_eq
        (by unfold toll strain; ring))
  next => rw [mul_zero]; exact hn

theorem entry_rate (hx : Mesh.Clear x m) {f : Twist → ℂ} (hr : 0 < r)
    (hf : Budget r C f) (y : Cell L H) :
    ‖entry (angle L H θ (s*v)) f x y - entry θ f x y‖ ≤
      toll L H s r m * (strain v r * C) * decay (r/8) x y := by
  obtain ⟨a,ha,hC⟩ := hf
  have ht := (entry_series ha (angle L H θ (s*v)) x y).sub (entry_series ha θ x y)
  have hn := mul_nonneg (mul_nonneg (toll_nn (L := L) (H := H) (r := r)
    (m := m) s) (strain_nn v hr.le)) (decay_pos (r/8) x y).le
  rw [← ht.tsum_eq]
  refine (norm_tsum_le_tsum_norm ht.summable.norm).trans
    (le_trans ?_ ((mul_le_mul_of_nonneg_left hC hn).trans_eq (by ring)))
  rw [mass,← tsum_mul_left]
  apply ht.summable.norm.tsum_le_tsum _ (ha.finite.mul_left _)
  intro a
  rw [← sub_mul,norm_mul,Harmonic.cost,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (winding_rate θ v s hx hr y a) (norm_nonneg _)

end Motion
end FCI.Box
