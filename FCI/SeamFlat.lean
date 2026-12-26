module

public import FCI.SeamFlow

/-!
# Verifying the flatness and current hypotheses for local interactions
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


omit [NeZero L] [NeZero H] in
theorem seam_norm (x : Cell L H) (A : EndC L H) (t : Twist) :
    ‖phased seamUnit x A t‖ ≤ ‖A‖ := pull_norm (seam_unit x t) _

theorem seam_remote (hy : Localized (R/16) b Y₁) (hR : 0 ≤ R)
    (hw : 2*(67*R) < (min L H:ℕ)) (x : Cell L H) (t : Twist) :
    let B := total seamUnit Y₁ t - phased seamUnit x (total seamUnit Y₁ 0) t
    Distant x R B ∧ ‖B‖ ≤ Fintype.card (Cell L H)*(b+b) := by
  have he : phased seamUnit x (total seamUnit Y₁ 0) t = ∑ y, phased seamUnit x (Y₁ y) t := by
    simp only [total,phased,seam_zero,Flow.pull_one,map_sum]
  dsimp only
  rw [he,total,← sum_sub_distrib]
  apply sum_remote
  · exact fun y B hb => (separated hR hw (hy.disk y) x t).1 B (hb.enlarge (by linarith))
  exact fun y => (norm_sub_le ..).trans (add_le_add
    ((seam_norm y _ t).trans (hy.norm y)) ((seam_norm x _ t).trans (hy.norm y)))

theorem seam_slope (hy : Localized (R/16) b Y₁) (hR : 0 ≤ R)
    (hw : 2*(67*R) < (min L H:ℕ)) (x : Cell L H) (hd : Axis d)
    (ha : Along (total seamUnit Y₁) d t A) :
    let B := A+adjointAction (total seamUnit Y₁ t) (gate x d)
    Distant x (64*R) B ∧ ‖B‖ ≤ 8*(Fintype.card (Cell L H):ℝ)^2*b := by
  have he : adjointAction (total seamUnit Y₁ t) (gate x d) =
      -(∑ y, bracket (gate x d) (phased seamUnit y (Y₁ y) t)) := by
    simp only [action,total,bracket,sum_mul,mul_sum,sum_sub_distrib,neg_sub]
  dsimp only
  rw [ha.unique (seam_total ..),he,← sub_eq_add_neg,total,← sum_sub_distrib,
    show 8*(Fintype.card (Cell L H):ℝ)^2*b = Fintype.card (Cell L H)*
      (4*Fintype.card (Cell L H)*b+4*Fintype.card (Cell L H)*b) by ring]
  apply sum_remote
  · exact fun y => (separated hR hw (hy.disk y) x t).2 d
  exact fun y => (norm_sub_le ..).trans (add_le_add
    ((seam_norm y _ t).trans (gate_bound y hd (hy.norm y)))
    (gate_bound x hd ((seam_norm y _ t).trans (hy.norm y))))

theorem seam_flat (hy : Localized (R/16) b Y₁) (hR : 0 ≤ R)
    (hw : 2*(67*R) < (min L H:ℕ))
    (hb : 8*(Fintype.card (Cell L H):ℝ)^2*b ≤ M) :
    Flat (total seamUnit Y₁) seamUnit R M where
  unit := seam_unit
  zero := seam_zero
  keep x t _ _ _ := seam_keep x t
  agree {x y} h {A} ha := seam_agree (x := x) (by linarith) ha
  remote x t := by
    obtain ⟨hd,hn⟩ := seam_remote hy hR hw x t
    have hc : 1 ≤ (Fintype.card (Cell L H):ℝ) := by exact_mod_cast Fintype.card_pos
    have hs : 0 ≤ b := (norm_nonneg _).trans (hy.norm 0)
    refine ⟨hd, hn.trans (le_trans ?_ hb)⟩
    rw [← two_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith) hs
  slope x t d hd := by
    refine ⟨gate x d,gate_skew x d,phased_derivative x d t,fun A ha => ?_⟩
    obtain ⟨hh,hn⟩ := seam_slope hy hR hw x hd ha
    exact ⟨hh,hn.trans hb⟩

end Flux
end FCI.Box
