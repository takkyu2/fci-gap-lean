module

public import FCI.ClearBox

/-!
# Separating winding cost from spatial decay of twisted matrix elements
-/

@[expose] public section
noncomputable section
open Real Finset
namespace FCI.Box.Mesh
open _root_.FCI.Frame Harmonic

variable {L H : ℕ} [NeZero L] [NeZero H] {x : Cell L H} {m r C : ℝ}

theorem Clear.winding (h : Clear x m) (hr : 0 ≤ r) (t s : Twist) (y : Cell L H) (z : Site) :
    ‖lump L H t (-loc x+loc y+-z) - lump L H s (-loc x+loc y+-z)‖ ≤
      2 * exp (-(r/2)*m) * decay (r/4) x y * weight r z := by
  have hn : 0 ≤ 2 * exp (-(r/2)*m) * decay (r/4) x y * weight r z :=
    mul_nonneg (mul_nonneg (by positivity) (decay_pos ..).le) (weight_pos ..).le
  by_cases ha : cellOf L H (-loc x+loc y+-z) = 0
  · have he := ha
    rw [map_add,map_add,map_neg,cellOf_loc,cellOf_loc,map_neg,← sub_eq_add_neg,
      sub_eq_zero] at he
    have hy : cellOf L H z = y-x := by rw [← he]; abel
    by_cases hz : (Harmonic.radius z:ℝ) ≤ m
    · have hu := h.loc_add z (le_trans (Nat.cast_le.mpr (Nat.le_add_right ..)) hz)
        (le_trans (Nat.cast_le.mpr (Nat.le_add_left ..)) hz)
      rw [hy,add_sub_cancel] at hu
      rw [show -loc x+loc y+-z = 0 by rw [hu]; abel]
      have hi : lump L H t 0 = lump L H s 0 := by simp [lump,chi,cis]
      rw [hi,sub_self,norm_zero]
      exact hn
    have hd := (sep_le (x := x) (y := y) hy).trans (norm_radius z)
    refine (norm_sub_le ..).trans ?_
    rw [lump_norm,lump_norm,ite_eq_left ha,one_add_one_eq_two,decay,weight,
      mul_assoc,mul_assoc,← exp_add,← exp_add]
    exact le_mul_of_one_le_right (by norm_num) (one_le_exp_iff.mpr (by
      linarith only [mul_le_mul_of_nonneg_left hd hr,mul_le_mul_of_nonneg_left (not_le.mp hz).le hr]))
  · refine (norm_sub_le ..).trans ?_
    rw [lump_norm,lump_norm,ite_eq_right ha,add_zero]
    exact hn

theorem Clear.entries (h : Clear x m) {f : Twist → ℂ} (hr : 0 ≤ r) (hf : Budget r C f)
    (t s : Twist) (y : Cell L H) :
    ‖Box.entry t f x y - Box.entry s f x y‖ ≤ (2*C*exp (-(r/2)*m)) * decay (r/4) x y := by
  obtain ⟨a,ha,hC⟩ := hf
  have ht := (entry_series ha t x y).sub (entry_series ha s x y)
  have hd := decay_pos (r/4) x y
  rw [← ht.tsum_eq]
  refine (norm_tsum_le_tsum_norm ht.summable.norm).trans
    (le_trans ?_ ((mul_le_mul_of_nonneg_left hC
      (by positivity : 0 ≤ 2 * exp (-(r/2)*m) * decay (r/4) x y)).trans_eq (by ring)))
  rw [mass,← tsum_mul_left]
  apply ht.summable.norm.tsum_le_tsum _ (ha.finite.mul_left _)
  intro z
  rw [← sub_mul,norm_mul,Harmonic.cost,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.winding hr t s y z) (norm_nonneg _)

end FCI.Box.Mesh
