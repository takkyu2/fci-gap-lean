module

public import FCI.Bose.Spin.Filter
public import FCI.MotionCAR

/-!
# A fixed positive aperture for the hard-core spectral filter
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Box Fock Cooling Screen
open Box.Mesh (Clear readout CrossTest)
variable {L H N n : ℕ} [NeZero L] [NeZero H] {t s : Twist} {x : Cell L H}
    {A B : EndC L H} {r C μ m R ε δ : ℝ}
    {i j : Orb (Cell L H)} {u v w : Space L H}

open Flow Flow.Resolution

def Isolated (L H N : ℕ) (μ δ : ℝ) :=
  ∀ t : Twist, Gap (ground L H t N) (boundedOp (hard L H t μ N)) 0 0 δ

theorem isolated : ∃ μ δ : ℝ, 0 < μ ∧ 0 < δ ∧ ∃ b : ℕ,
    ∀ (L H N : ℕ) [NeZero L] [NeZero H], b ≤ L → b ≤ H → L*H = 2*N →
      Isolated L H N μ δ := by
  obtain ⟨μ,d,hμ,hd,b,h⟩ := uniform_gap
  have hp := mul_pos hμ hd
  refine ⟨μ,μ*d,hμ,hp,b+3,fun L H N _ _ hl hh hm t => ?_⟩
  have hn : 3 ≤ N := by
    have hh' := Nat.mul_le_mul (show 3 ≤ L by omega) (show 3 ≤ H by omega)
    omega
  obtain ⟨hnn,_,_,he,_⟩ := h L H (by omega) (by omega) N hm hn μ ⟨hμ,le_rfl⟩ t
  have hs : star (boundedOp (hard L H t μ N)) = boundedOp (hard L H t μ N) := by
    rw [Motion.bAdj,hard_hermitian]
  refine ⟨hp,by positivity,le_rfl,hs,fun v hv => ?_,?_⟩
  · change hard L H t μ N v ∈ _
    rw [parent_kills hv]
    exact (ground L H t N).zero_mem
  rw [Flow.centered,Complex.ofReal_zero,zero_smul,sub_zero]
  refine ⟨hs,fun v => ?_,fun v hv => ?_,he⟩
  · rw [neg_zero,zero_mul]
    exact hnn v
  rw [zero_mul]
  change energy (hard L H t μ N) v ≤ _
  rw [energy,parent_kills hv,inner_zero_right,Complex.zero_re]

structure Test (x : Cell L H) (m : ℝ) (A : EndC L H) : Prop where
  size : 1 ≤ m
  localOp : Supported (sites (inside x m)) 0 A
  norm : ‖A‖ ≤ 1
  self : star A = A

theorem Test.series (h : Test x m A) (p : Bounds) :
    Series (fast L H p.pos) x (exp (4*p.r*m)) A := by
  refine (Series.atom (d := fast L H p.pos) (x := x) (zero_le_one.trans h.size) h.localOp).mono ?_
  exact mul_le_of_le_one_left (exp_pos _).le h.norm

end FCI.Bose.Spin
