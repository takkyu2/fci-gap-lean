module

public import FCI.Rim

/-!
# A winding expansion with an arbitrary real-linear probe on each outgoing edge
-/

@[expose] public section
noncomputable section
open Real Finset
open scoped Fin.CommRing
namespace FCI.Box.Patch
open _root_.FCI.Frame Cooling Fock Screen Harmonic


variable {L H : ℕ} [NeZero L] [NeZero H]

abbrev Probe (L H : ℕ) := Cell L H → ℂ →L[ℝ] ℝ

def edge (θ : Twist) (x : Cell L H) (u : Probe L H) (a : Site → ℂ) (z : Site) : ℝ :=
  u (x + cellOf L H z) (lump L H θ (-loc x + loc (x + cellOf L H z) + -z)*a z)

theorem edge_value (θ : Twist) (x : Cell L H) (u : Probe L H) (a : Site → ℂ) (z : Site)
    (h : loc (x + cellOf L H z) = loc x + z) :
    edge θ x u a z = u (x + cellOf L H z) (a z) := by
  have he : lump L H θ 0 = 1 := by
    simpa [lump,chi,cis,Cell] using (scale_sq (L := L) (H := H))
  rw [edge,h,neg_add_cancel_left,add_neg_cancel,he,one_mul]

theorem edge_bound (θ : Twist) (x : Cell L H) (u : Probe L H) (a : Site → ℂ) (z : Site)
    (h : ∀ y c, |u y c| ≤ 4*‖c‖) :
    |edge θ x u a z| ≤ 4*‖a z‖ := by
  refine (h _ _).trans ?_
  rw [norm_mul,lump_norm]
  split <;> simp

theorem row_series (θ : Twist) (x : Cell L H) (u : Probe L H) (p : HopRate) (i j : Fin 2) :
    HasSum (edge θ x u (fun z => hop z i j)) (∑ y, u y (hopping L H θ (x,i) (y,j))) := by
  have h (y : Cell L H) : HasSum (fun z =>
      u y (lump L H θ (-loc x+loc y+-z)*hop z i j)) (u y (hopping L H θ (x,i) (y,j))) := by
    rw [hopping,fold_entry]
    exact (entry_series (p.series i j) θ x y).mapL (u y)
  refine (hasSum_sum (s := univ) fun y _ => h y).congr_fun fun z => ?_
  rw [sum_eq_single (x+cellOf L H z)]
  · rfl
  · intro y _ hy
    have hl : lump L H θ (-loc x+loc y+-z) = 0 := by
      rw [← norm_eq_zero,lump_norm,ite_eq_right]
      rw [map_add,map_add,map_neg,map_neg,cellOf_loc,cellOf_loc,← sub_eq_add_neg,sub_eq_zero]
      intro he
      exact hy (by rw [← he,add_neg_cancel_left])
    rw [hl,zero_mul,map_zero]
  · simp

variable {D : ℕ} [NeZero D] {hL : L ≤ D} {hH : H ≤ D}
    {u : Cell L H → Probe D D} {v : Cell L H → Probe L H}

theorem edge_total (t s : Twist) (z : Site) (a : Site → ℂ)
    (hu : ∀ x y c, |u x y c| ≤ 4*‖c‖)
    (hv : ∀ x y c, |v x y c| ≤ 4*‖c‖)
    (he : ∀ x y, u x (embed hL hH y) = v x y) :
    |∑ x, (edge t (embed hL hH x) (u x) a z - edge s x (v x) a z)| ≤
      16*radius z*(L+(H:ℝ))*‖a z‖ := by
  rw [← sum_subset (subset_univ (rim L H (radius z))) (fun x _ hx => ?_)]
  · refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g := fun _ => 8*‖a z‖) ?_).trans ?_)
    · intro x _
      refine (abs_sub ..).trans ((add_le_add (edge_bound _ _ _ _ _ (hu x))
        (edge_bound _ _ _ _ _ (hv x))).trans_eq ?_)
      ring
    · rw [sum_const,nsmul_eq_mul]
      have hb : ((rim L H (radius z)).card : ℝ) ≤ 2*radius z*(L+(H:ℝ)) := by
        exact_mod_cast rim_bound L H (radius z)
      exact (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ 8*‖a z‖)).trans_eq (by ring)
  · have hy := (off_rim hx).loc_add z (Nat.cast_le.mpr (Nat.le_add_right ..))
      (Nat.cast_le.mpr (Nat.le_add_left ..))
    have hd := embed_add hL hH hy
    have hg : loc (embed hL hH x + cellOf D D z) = loc (embed hL hH x) + z := by
      rw [← hd]; exact hy
    rw [edge_value _ _ _ _ _ hg,edge_value _ _ _ _ _ hy,← hd,he,sub_self]

end FCI.Box.Patch
