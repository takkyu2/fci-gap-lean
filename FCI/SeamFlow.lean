module

public import FCI.SeamDisk
public import FCI.SeamAgree

/-!
# Currents and finite differences of threaded local terms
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


def wireFlow (Y₁ : Terms L H) (d : Twist) : Terms L H :=
  fun y => bracket (gate y d) (Y₁ y)

omit [NeZero L] [NeZero H] in
theorem seam_total (Y₁ : Terms L H) (t d : Twist) :
    Along (total seamUnit Y₁) d t (total seamUnit (wireFlow Y₁ d) t) := by
  unfold Along total
  exact HasDerivAt.fun_sum fun x _ => phased_local x d t (Y₁ x)

theorem seam_current (hy : Localized (R/16) b Y₁) (hd : Axis d)
    (hb : 4*Fintype.card (Cell L H)*b ≤ M) :
    Current (total seamUnit Y₁) seamUnit d R M (wireFlow Y₁ d) where
  disk x := gate_disk x d (hy.disk x)
  norm x := (gate_bound x hd (hy.norm x)).trans hb
  sum t := seam_total Y₁ t d

theorem separated (hR : 0 ≤ R) (hw : 2*(67*R) < (min L H:ℕ)) (ha : Disk y (R/16) A)
    (x : Cell L H) (t : Twist) :
    Distant x (64*R) (phased seamUnit y A t - phased seamUnit x A t) ∧
    ∀ d, Distant x (64*R) (phased seamUnit y (bracket (gate y d) A) t -
      bracket (gate x d) (phased seamUnit y A t)) := by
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

end Flux
end FCI.Box
