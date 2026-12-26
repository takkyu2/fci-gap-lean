module

public import FCI.PatchLink

/-!
# The boundary contribution of the unprojected two-orbital hopping
-/

@[expose] public section
noncomputable section
open Real Finset
open scoped Fin.CommRing
namespace FCI.Box.Patch
open _root_.FCI.Frame Cooling Fock Screen Harmonic


namespace Change

variable {L H D : ℕ} [NeZero L] [NeZero H] [NeZero D] {hL : L ≤ D} {hH : H ≤ D}
    (q : Change (orb (embed hL hH))) (a : Fibres (orb (embed hL hH)))

theorem four (F G : Fin 2 → Fin 2 → ℝ) (b c : ℝ) (h : ∀ i j, |F i j - G i j| ≤ b*c) :
    |(∑ i, ∑ j, F i j) - ∑ i, ∑ j, G i j| ≤ 4*b*c := by
  simp only [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun i _ =>
    (abs_sum_le_sum_abs ..).trans (sum_le_sum (fun j _ => h i j)))).trans_eq ?_)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  ring

theorem kinetic (p : HopRate) (t s : Twist) :
    |q.φ (boundedOp (dΓ (hopping D D t))) -
      q.φ (a.includeOp (boundedOp (dΓ (hopping L H s))))| ≤ 4*(p.C/p.r)*(L+(H:ℝ)) := by
  let f := orb (embed hL hH)
  let F := fun x y => q.both (f x) y (hopping D D t (f x) y)
  let G := fun x y => q.pick (f x) (f y) (hopping L H s x y)
  rw [q.outer (hopping_hermitian t),q.inner a]
  change |(∑ x, ∑ y, F x y) - (∑ x, ∑ y, G x y)| ≤ _
  rw [reorder F,reorder G]
  have hb (i j : Fin 2) :
      |(∑ x, ∑ y, F (x,i) (y,j)) - ∑ x, ∑ y, G (x,i) (y,j)| ≤
        p.C/p.r*(L+(H:ℝ)) :=
    comparison (hL := hL) (hH := hH)
      (u := fun x y => q.both (f (x,i)) (y,j))
      (v := fun x y => q.pick (f (x,i)) (f (y,j))) t s p i j
      (fun _ _ _ => q.both_bound ..) (fun _ _ _ => q.pick_bound ..)
      (fun x y => q.both_in (x,i) (y,j))
  exact four _ _ _ _ hb

end Change

end FCI.Box.Patch
