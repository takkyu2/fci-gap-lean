module

public import FCI.LocalLoad
public import FCI.PulseStar
public import FCI.JumpSchur

/-!
# The generator form for a family annihilating a dark subspace

The localized pieces of a jump need not annihilate the subspace.
All commutators in the load estimate use the full jump.
-/

@[expose] public section
noncomputable section
open Real Finset
namespace FCI.Box
open Cooling

variable {L H : ℕ} [NeZero L] [NeZero H] {p : Pulse (Space L H)}
    {V : Submodule ℂ (Space L H)} {r M W ν l N : ℝ} {x : Cell L H}
    {A : EndC L H} {Y : Cell L H → EndC L H}

def Dark (p : Pulse (Space L H)) (V : Submodule ℂ (Space L H)) := Kills V p.rate

namespace JumpTerms
variable (b : JumpTerms p r M W)

theorem local_form (hd : Dark p V) (hv : ν ≤ r) (ha : SqrtTail x 0 ν l N A)
    (hk : Kills V A) (hs : star A = A) (q : ℕ) (v : Space L H) :
    |Cooling.val (p.gen A) v| ≤ 6*N*M *
    ∑ i, p.a i * (commWeight ν l q (rootDist x (b.center i)) *
      loadAt V ν q v x * ‖p.op i v‖) := by
  refine (p.abs_form_comm hs v).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases he : p.a i = 0
  · simp only [he,zero_mul,mul_zero,le_refl]
  have hj : Kills V (p.op i) := fun w hw => (p.outcome_zero (hd w hw) i).resolve_left he
  have ho := (ha.commutator (b.tail ha.pos hv i)).load (hk.comm hj) q v
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ho (norm_nonneg _))
    (p.pos _)).trans_eq ?_
  unfold commWeight
  ring

include b in
theorem family_form (hd : Dark p V) (hp : 0 < ν) (hv : ν ≤ r) (hl : 1 ≤ l)
    (hn : 0 ≤ N) (hm : 0 ≤ M)
    (ha : ∀ x, SqrtTail x 0 ν l N (Y x)) (hk : ∀ x, Kills V (Y x))
    (hs : ∀ x, star (Y x) = Y x) (q : ℕ) (v : Space L H) :
    ∑ x, |Cooling.val (p.gen (Y x)) v| ≤
      6*N*M * (√W * (commTotal ν q * l^(q+4)) * loadTotal V ν q v * √(Cooling.val p.rate v)) := by
  refine (sum_le_sum (s := univ) fun x _ => b.local_form hd hv
    (ha x) (hk x) (hs x) q v).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (b.schur hp hl q (loadAt_nn V ν q v) v) (by positivity)

end JumpTerms
end FCI.Box
