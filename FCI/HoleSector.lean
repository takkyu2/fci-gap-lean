module

public import FCI.ShellCost

/-!
# From local expectations on deficient sectors to the full zero space
-/

@[expose] public section
noncomputable section
open Finset Real Filter Topology
namespace FCI.Box
open Fock Cooling

variable {L H N n : ℕ} [NeZero L] [NeZero H] {t : Twist} {d : ℕ}
    {Z ν l M : ℝ} {v : Space L H} {Y : Cell L H → EndC L H}

theorem HoleTest.shells (h : HoleTest L H N t d Z) (hd : 0 < d) (hz : 0 ≤ Z)
    (hn : n < N) (hv : v ∈ ground L H t n) (hy : ∀ x, SqrtTail x 0 ν l M (Y x)) :
    |deviation (ground L H t N) v (∑ x, Y x)| ≤
    holeFactor ν d * (Z * (N-(n:ℝ)) * ‖v‖^2) * l^d * M := by
  choose A ha ht hs using fun x => (hy x).shells
  let F := deviation (ground L H t N) v
  have hl := (hy 0).one
  have hm := (hy 0).nn
  have hp := (hy 0).pos
  have hc : 0 ≤ (N:ℝ) - n := sub_nonneg.mpr (by exact_mod_cast hn.le)
  refine hole_shells (f := fun i => F (∑ x, A x i)) hp hl hm (by positivity) hd
    (by simp [ha]) (F.continuous.continuousAt.tendsto.comp (tendsto_finsetSum univ
      (fun x _ => ht x))) ?_
  intro i
  rw [← map_sub,← sum_sub_distrib]
  exact h n hn v hv _ (by linarith [Nat.cast_nonneg (α := ℝ) i])
    _ (mul_nonneg (by positivity) (attenuation_pos ..).le) _ (fun x => hs x i)

theorem HoleTest.defect (h : HoleTest L H N t d Z) (hd : 0 < d) (hz : 0 ≤ Z)
    (hy : Tests (ground L H t N) ν l M Y) :
    DefectBound t N (∑ x, Y x) (holeFactor ν d * Z * l^d * M) := by
  intro n hn v hv
  have hk := Kills.total (fun x => (hy x).2.1)
  rcases hn.eq_or_lt with rfl|h₁
  · rw [Cooling.val,hk _ hv,inner_zero_right,Complex.zero_re,abs_zero,sub_self,mul_zero,zero_mul]
  rw [← hk.deviation]
  exact (h.shells hd hz h₁ hv (fun x => (hy x).1)).trans_eq (by ring)

theorem Tests.conserves {V : Submodule ℂ (Space L H)} (hy : Tests V ν l M Y) :
    Conserves (∑ x, Y x : EndC L H).toLinearMap :=
  (Supported.sum fun x _ => (hy x).1.global).conserves

end FCI.Box
