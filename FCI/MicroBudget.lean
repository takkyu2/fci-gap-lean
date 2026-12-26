module

public import FCI.OnsiteBudget

/-!
# Local interaction norms of the parent and a volume-independent truncation
-/

@[expose] public section
noncomputable section
open Finset Module Real Filter Topology
namespace FCI.Box
open Fock Cooling Screen
open Radius (Distributed Series Scale)

variable {L H N : ℕ} [NeZero L] [NeZero H] {t : Twist} {V : Submodule ℂ (Space L H)}
  {A B : EndC L H} {x : Cell L H} {ν a ε η m z M : ℝ}

variable {r C μ : ℝ} {hr : 0 < r}

namespace HopRate
variable (p : HopRate)

def base (μ : ℝ) := 4*volumeSum p.r*p.C+1+|μ| * 3
def loss (R : ℕ) := 4*volumeSum p.r*p.tail R

theorem base_nn (μ : ℝ) : 0 ≤ p.base μ := by
  have := volumeSum_pos p.r
  have := p.nn
  unfold base
  positivity

theorem tail_nn (R : ℕ) : 0 ≤ p.tail R := mul_nonneg (exp_pos _).le p.nn

theorem physical (hm : L*H = 3*N) (t : Twist) (μ : ℝ) :
    Distributed (fast L H p.pos) (p.base μ) (boundedOp (parent L H t μ N)) := by
  have hh := distribute_dΓ p.pos p.nn (p.entry_bound (L := L) (H := H) t)
  have hd := ((distribute_debt p.pos hm).mul (μ:ℂ)).neg
  rw [Complex.norm_real,Real.norm_eq_abs] at hd
  have hu := (hh.add (distribute_repulsion L H p.pos)).add hd
  rw [← sub_eq_add_neg] at hu
  exact hu

theorem cut (L H N R : ℕ) [NeZero L] [NeZero H] (t : Twist) (μ : ℝ) :
    Distributed (fast L H p.pos) (p.loss R)
      (boundedOp (truncated L H R t μ N - parent L H t μ N)) := by
  rw [truncate_diff]
  exact distribute_dΓ p.pos (p.tail_nn R) (p.tail_bound R t)

theorem radius {j : ℝ} (hj : 0 < j) : ∃ R₀ : ℕ, ∀ R ≥ R₀, p.loss R ≤ j := by
  have hi := attenuation_tends (show 0 < 10*p.r by have := p.pos; positivity)
  have ht : Tendsto p.loss atTop (𝓝 0) := by
    simpa only [zero_mul,mul_zero] using! (hi.mul_const p.C).const_mul (4*volumeSum p.r)
  exact eventually_atTop.mp (ht.eventually (ge_mem_nhds hj))

end HopRate

def PathLocal (hr : 0 < r) (M : ℝ) (W : Op (Orb (Cell L H))) :=
  W.IsSymmetric ∧ Distributed (fast L H hr) M (boundedOp W)

theorem PathLocal.add {W Z : Op (Orb (Cell L H))} {j : ℝ} (h : PathLocal hr M W)
    (k : PathLocal hr j Z) : PathLocal hr (M+j) (W+Z) := ⟨h.1.add k.1,h.2.add k.2⟩

theorem PathLocal.self {W : Op (Orb (Cell L H))} (h : PathLocal hr M W) :
    star (boundedOp W) = boundedOp W := by
  apply ContinuousLinearMap.ext
  intro w
  apply ext_inner_left ℂ
  intro v
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
  exact h.1 v w

theorem PathLocal.conserves {W : Op (Orb (Cell L H))} (h : PathLocal hr M W) :
    Conserves W := h.2.full.conserves

theorem HopRate.truncate (p : HopRate) (L H N R : ℕ) [NeZero L] [NeZero H]
    (t : Twist) (μ : ℝ) :
    PathLocal p.pos (p.loss R) (truncated L H R t μ N - parent L H t μ N) :=
  ⟨(truncated_symm R t μ N).sub (Level.symm (parent_hermitian ..)),p.cut ..⟩

end FCI.Box
