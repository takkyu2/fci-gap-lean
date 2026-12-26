module

public import FCI.SeamFlat

/-!
# The winding sum of the finite hopping symbol in real space
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
namespace FCI.Box
open Cooling Fock Screen Flow Flow.Resolution
namespace Flux

variable {L H : ℕ} [NeZero L] [NeZero H] {r R ρ δ η m b M ε : ℝ}
    {A B C D K J U : EndC L H} {x y : Cell L H} {V : Submodule ℂ (Space L H)}
    {n : ℕ} {t : Twist}
variable {X Y P G : EndC L H} {d : Twist} {c s : ℝ}
variable {F Q : Field L H} {W : Cell L H → Field L H}

open _root_.FCI.Frame
open scoped Fin.CommRing ComplexConjugate
variable {z : Cell L H} {u v : Site}

variable {D₀ : ℝ} {Y₁ Y₂ : Terms L H}


open Harmonic
variable {R₀ N : ℕ} {μ : ℝ} {i j : Fin 2}

omit [NeZero L] [NeZero H] in
theorem fold_cut (R₀ : ℕ) (t : Twist) (x y : Cell L H) (i j : Fin 2) :
    fold L H t (cut R₀) (x,i) (y,j) =
      ∑ z ∈ Harmonic.ball R₀, lump L H t (-loc x+loc y-z) * hop z i j := by
  rw [fold_entry]
  have he (k : Cell L H) : fibre t (cut R₀) k i j =
      ∑ z ∈ Harmonic.ball R₀, character z (momentum t k) * hop z i j :=
    cut_entry R₀ i j (momentum t k)
  simp only [he,lump,char_at,sub_eq_add_neg,chi_add,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

theorem lump_turn (x y : Cell L H) (t : Twist) :
    lump L H t (turn L H (jump x y)) = wire x y t := by
  have h (k : Cell L H) : chi t k (turn L H (jump x y)) = wire x y t := by
    simp only [chi,turn,wind_cis,jump,wire,angle,cis_add]
  simp only [lump,h,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_mul]
  rw [← mul_assoc,scale_sq,one_mul]

theorem lump_miss (t : Twist) (h : cellOf L H u ≠ y-x) :
    lump L H t (-loc x+loc y-u) = 0 := by
  have he : cellOf L H (-loc x+loc y-u) ≠ 0 := by
    rw [map_sub,map_add,map_neg,cellOf_loc,cellOf_loc,sub_ne_zero]
    exact (show -x+y = y-x by abel) ▸ Ne.symm h
  exact norm_eq_zero.mp (by rw [lump_norm,ite_eq_right he])

theorem cut_outside (R₀ : ℕ) (t : Twist) (hs : 2*(R₀:ℝ) < sep x y) (i j : Fin 2) :
    fold L H t (cut R₀) (x,i) (y,j) = 0 := by
  rw [fold_cut]
  refine sum_eq_zero (fun z hz => ?_)
  have ha : (Harmonic.radius z:ℝ) ≤ R₀ := by exact_mod_cast (in_ball ..).mp hz
  rw [lump_miss t (x := x) (y := y) (u := z) (fun he => by
    linarith [sep_le he,norm_radius z]),zero_mul]

theorem cut_wire (hr : 4*(R₀:ℝ) < (min L H:ℕ)) (t : Twist) (x y : Cell L H) (i j : Fin 2) :
    fold L H t (cut R₀) (x,i) (y,j) =
      wire x y t * fold L H 0 (cut R₀) (x,i) (y,j) := by
  rw [fold_cut,fold_cut,mul_sum]
  refine sum_congr rfl (fun z hz => ?_)
  by_cases he : cellOf L H z = y-x
  · have ha : (Harmonic.radius z:ℝ) ≤ R₀ := by exact_mod_cast (in_ball ..).mp hz
    have hh : 2*‖Z z‖ < (min L H:ℕ) := by linarith [norm_radius z]
    rw [← lift_jump he (hh.trans_le (Nat.cast_le.mpr (min_le_left ..)))
      (hh.trans_le (Nat.cast_le.mpr (min_le_right ..))),lump_turn,lump_turn]
    simp [wire,angle]
  rw [lump_miss t he,lump_miss 0 he,zero_mul,mul_zero]

end Flux
end FCI.Box
