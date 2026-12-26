module

public import FCI.Bose.Spin.Sample
public import FCI.Bose.Spin.Hops
public import FCI.PatchWeight

/-!
# Winding corrections at the boundary of a spin patch
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin.Patch
open Box _root_.FCI.Frame Cooling Fock Screen Harmonic Box.Patch
open scoped Fin.CommRing

section
variable {L H : ℕ} [NeZero L] [NeZero H]
theorem row_series (θ : Twist) (x : Cell L H) (u : Probe L H) (p : Short.Rate) (i j : Fin 2) :
    HasSum (edge θ x u (fun z => Short.edge z i j)) (∑ y, u y (kin L H θ (x,i) (y,j))) := by
  have h (y : Cell L H) : HasSum (fun z =>
      u y (lump L H θ (-loc x+loc y+-z)*Short.edge z i j)) (u y (kin L H θ (x,i) (y,j))) := by
    rw [kin,fold_entry]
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
end

section
variable {L H D : ℕ} [NeZero L] [NeZero H] [NeZero D] {hL : L ≤ D} {hH : H ≤ D}
    {u : Cell L H → Probe D D} {v : Cell L H → Probe L H}

theorem comparison (t s : Twist) (p : Short.Rate) (i j : Fin 2)
    (hu : ∀ x y c, |u x y c| ≤ 4*‖c‖)
    (hv : ∀ x y c, |v x y c| ≤ 4*‖c‖)
    (he : ∀ x y, u x (embed hL hH y) = v x y) :
    |(∑ x, ∑ y, u x y (kin D D t (embed hL hH x,i) (y,j))) -
      (∑ x, ∑ y, v x y (kin L H s (x,i) (y,j)))| ≤ p.C/p.r*(L+(H:ℝ)) := by
  have hr := p.pos
  have ht := hasSum_sum (s := univ) (fun x _ =>
    (row_series t (embed hL hH x) (u x) p i j).sub (row_series s x (v x) p i j))
  rw [sum_sub_distrib] at ht
  rw [← Real.norm_eq_abs]
  refine (ht.norm_le_of_bounded ((p.series i j).finite.hasSum.mul_left ((L+(H:ℝ))/p.r)) ?_).trans ?_
  rotate_left
  · change (L+(H:ℝ))/p.r * mass (20*p.r) (fun z => Short.edge z i j) ≤ _
    refine (mul_le_mul_of_nonneg_left (Short.mass_le_total (20*p.r) i j)
      (show 0 ≤ (L+(H:ℝ))/p.r by positivity)).trans_eq ?_
    unfold Short.Rate.C
    ring
  · intro z
    rw [Real.norm_eq_abs]
    refine (edge_total t s z (fun a => Short.edge a i j) hu hv he).trans ?_
    simp only [Harmonic.cost,Harmonic.weight]
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have hx : 16*p.r*Harmonic.radius z ≤ exp (20*p.r*Harmonic.radius z) := by
      linarith only [mul_nonneg hr.le (Nat.cast_nonneg (Harmonic.radius z):0 ≤ (Harmonic.radius z:ℝ)),
        Real.add_one_le_exp (20*p.r*Harmonic.radius z)]
    exact le_trans (le_of_eq (by field_simp)) (mul_le_mul_of_nonneg_left hx
      (show 0 ≤ (L+(H:ℝ))/p.r by positivity))
end

end FCI.Bose.Spin.Patch
