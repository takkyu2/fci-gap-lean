module

public import FCI.Bose.Spin.Seam

/-!
# Spin currents from a local lift of the two twists
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Box Fock Cooling Screen Flow Flow.Resolution
open Box.Flux (Field Along Axis cell_bound phased Budget Terms total sum_bound total_bracket
    Square act field act_apply act_mul act_matrix field_along op_along along_variation
    Approximation approx_variation bracket_size curvature_scale propagation propagation_anti
    Control controls error_drop)
namespace Response
open Box.Flux (wire angle jump wire_triangle wire_same phaseSum seam_eq seam_unit seam_zero seam_one
    diagOp diag_apply gate gate_skew gate_norm phased_local phased_derivative seam_total wireFlow
    gate_bound seam_norm total_smooth total_turn)

section
variable {L H : ℕ} [NeZero L] [NeZero H] {r R ρ δ η m b M ε : ℝ}
    {A B C D K J U : EndC L H} {x y : Cell L H} {V : Submodule ℂ (Space L H)}
    {n : ℕ} {t : Twist}
variable {X Y P G : EndC L H} {d : Twist} {c s : ℝ}
variable {F Q : Field L H} {W : Cell L H → Field L H}

open _root_.FCI.Frame
open scoped Fin.CommRing ComplexConjugate
variable {z : Cell L H} {u v : Site}

variable {D₀ : ℝ} {Y₁ Y₂ : Terms L H}


theorem seam_current (hy : Localized (R/16) b Y₁) (hd : Axis d)
    (hb : 4*Fintype.card (Cell L H)*b ≤ M) :
    Current (total seamUnit Y₁) seamUnit d R M (wireFlow Y₁ d) where
  disk x := gate_disk x d (hy.disk x)
  norm x := (gate_bound x hd (hy.norm x)).trans hb
  sum t := seam_total Y₁ t d

theorem separated (hR : 0 ≤ R) (hw : 2*(67*R) < (min L H:ℕ)) (ha : Disk y (R/16) A)
    (x : Cell L H) (t : Twist) :
    Distant x (64*R) (phased seamUnit y A t - phased seamUnit x A t) ∧
    ∀ d, Distant x (64*R) (phased seamUnit y (Resolution.bracket (gate y d) A) t -
      Resolution.bracket (gate x d) (phased seamUnit y A t)) := by
  by_cases hh : sep x y ≤ 65*R
  · have he : phased seamUnit y A = phased seamUnit x A :=
      funext (seam_agree (by linarith) ha)
    constructor
    · rw [he,sub_self]
      exact fun B _ => Commute.zero_left B
    intro d
    have hi := phased_local y d t A
    rw [he] at hi
    rw [he,hi.unique (phased_derivative x d t A),sub_self]
    exact fun B _ => Commute.zero_left B
  have hf : 64*R + R/16 < sep x y := by linarith
  exact ⟨fun B h => ((seam_keep y t ha).far hf B h).sub_left ((seam_keep x t ha).far hf B h),
    fun d B h => ((seam_keep y t (gate_disk y d ha)).far hf B h).sub_left
      ((gate_disk x d (seam_keep y t ha)).far hf B h)⟩

theorem sum_remote (hd : ∀ x, Distant y R (Y₁ x)) (hn : ∀ x, ‖Y₁ x‖ ≤ b) :
    Distant y R (∑ x, Y₁ x) ∧ ‖∑ x, Y₁ x‖ ≤ Fintype.card (Cell L H)*b := by
  constructor
  · intro B hb
    show _ * _ = _ * _
    rw [sum_mul,mul_sum]
    exact sum_congr rfl (fun x _ => (hd x B hb).eq)
  refine (norm_sum_le ..).trans ((sum_le_sum (s := univ) fun i _ => hn i).trans_eq ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]
end

section
variable {L H : ℕ} [NeZero L] [NeZero H] {r R ρ δ η m b M ε : ℝ}
    {A B C D K J U : EndC L H} {x y : Cell L H} {V : Submodule ℂ (Space L H)}
    {n : ℕ} {t : Twist}
variable {X Y P G : EndC L H} {d : Twist} {c s : ℝ}
variable {F Q : Field L H} {W : Cell L H → Field L H}

open _root_.FCI.Frame
open scoped Fin.CommRing ComplexConjugate
variable {z : Cell L H} {u v : Site}

variable {D₀ : ℝ} {Y₁ Y₂ : Terms L H}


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
    ((Box.Flux.seam_norm y _ t).trans (hy.norm y)) ((Box.Flux.seam_norm x _ t).trans (hy.norm y)))

theorem seam_slope (hy : Localized (R/16) b Y₁) (hR : 0 ≤ R)
    (hw : 2*(67*R) < (min L H:ℕ)) (x : Cell L H) (hd : Axis d)
    (ha : Along (total seamUnit Y₁) d t A) :
    let B := A+adjointAction (total seamUnit Y₁ t) (gate x d)
    Distant x (64*R) B ∧ ‖B‖ ≤ 8*(Fintype.card (Cell L H):ℝ)^2*b := by
  have he : adjointAction (total seamUnit Y₁ t) (gate x d) =
      -(∑ y, Resolution.bracket (gate x d) (phased seamUnit y (Y₁ y) t)) := by
    simp only [action,total,Resolution.bracket,sum_mul,mul_sum,sum_sub_distrib,neg_sub]
  dsimp only
  rw [ha.unique (seam_total ..),he,← sub_eq_add_neg,total,← sum_sub_distrib,
    show 8*(Fintype.card (Cell L H):ℝ)^2*b = Fintype.card (Cell L H)*
      (4*Fintype.card (Cell L H)*b+4*Fintype.card (Cell L H)*b) by ring]
  apply sum_remote
  · exact fun y => (separated hR hw (hy.disk y) x t).2 d
  exact fun y => (norm_sub_le ..).trans (add_le_add
    ((Box.Flux.seam_norm y _ t).trans (gate_bound y hd (hy.norm y)))
    (gate_bound x hd ((Box.Flux.seam_norm y _ t).trans (hy.norm y))))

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
end

end Response

end FCI.Bose.Spin
