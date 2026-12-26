module

public import FCI.Bose.Spin.Guide
public import FCI.Bose.Spin.Offset
public import FCI.Bose.Short.Path
public import FCI.PhysicalIsland

/-!
# Local cost of cutting the actual spin hopping
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Box Fock Cooling Screen Flow
variable {L H N : ℕ} [NeZero L] [NeZero H] {t : Twist} {V : Submodule ℂ (Space L H)}
  {A B : EndC L H} {x : Cell L H} {ν a ε η m z M : ℝ}
variable {r C μ : ℝ} {hr : 0 < r}

section
variable (p : Short.Rate)
def loss (R : ℕ) := 4*volumeSum p.r*p.tail R
end

section
variable (p : Short.Rate)
theorem tail_nn (R : ℕ) : 0 ≤ p.tail R := mul_nonneg (exp_pos _).le p.nn
end

section
variable (p : Short.Rate)
theorem cut (L H N R : ℕ) [NeZero L] [NeZero H] (t : Twist) (μ : ℝ) :
    Distributed (fast L H p.pos) (loss p R)
      (boundedOp (Short.truncated L H R t μ N - hard L H t μ N)) := by
  rw [Short.truncate_diff]
  exact distribute_hop p.pos (tail_nn p R) (p.tail_bound R t)

theorem radius {j : ℝ} (hj : 0 < j) : ∃ R₀ : ℕ, ∀ R ≥ R₀, loss p R ≤ j := by
  have hi := attenuation_tends (show 0 < 10*p.r by have := p.pos; positivity)
  have ht : Tendsto (loss p) atTop (𝓝 0) := by
    simpa only [zero_mul,mul_zero] using! (hi.mul_const p.C).const_mul (4*volumeSum p.r)
  exact eventually_atTop.mp (ht.eventually (ge_mem_nhds hj))
end

section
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

theorem truncate (p : Short.Rate) (L H N R : ℕ) [NeZero L] [NeZero H]
    (t : Twist) (μ : ℝ) :
    PathLocal p.pos (loss p R) (Short.truncated L H R t μ N - hard L H t μ N) :=
  ⟨(Short.truncated_symm R t μ N).sub (Level.symm (hard_hermitian ..)),cut p ..⟩
end

end FCI.Bose.Spin
