module

public import FCI.Bose.Spin.Tails
public import FCI.DefectBound
public import FCI.Bose.UniformGap

/-!
# Decomposing the stationary subspace into spin hole sectors
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Box Fock Screen Cooling Bridge
variable {L H N n : ℕ} [NeZero L] [NeZero H] {t : Twist} {x : Cell L H}
    {l m ν M b : ℝ} {d : ℤ} {A : EndC L H} {X : Relax.Action L H}
    {V : Submodule ℂ (Space L H)} {q : ℕ}
open Canonical (spinCost spinCost_zero)
variable {ψ : Space L H}

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℕ → Prop) [DecidablePred p]

theorem lower_mask (i : ι) (v : State ι) :
    lower i (mask p v) = mask (fun n => p (n+1)) (lower i v) := by
  apply PiLp.ext
  intro s
  by_cases hi : i ∈ s
  · simp [mask_at,lower_at,hi]
  simp [mask_at,lower_at,hi,card_insert_of_notMem hi]

theorem row_mask (f : ι → ℂ) (v : State ι) :
    Bose.row f (mask p v) = mask (fun n => p (n+1)) (Bose.row f v) := by
  simp only [Bose.row_apply,lower_mask,map_sum,map_smul]
end

theorem ground_slice (h : spinCost t ψ = 0) (n : ℕ) :
    slice n ψ ∈ Bose.ground L H t n := by
  have hv : slice n ψ = mask (· = n) ψ := rfl
  obtain ⟨hl,hp⟩ := spinCost_zero.mp h
  refine ⟨fun i => ?_,slice_sector _ _,fun z => ?_⟩
  · rw [hv,row_mask,hl i,map_zero]
  have he := hp z
  unfold diagonalPair probe at he
  rw [diagonalPair,hv,Bose.probe,row_mask,row_mask,he,map_zero]

theorem index_le (hm : L*H = 2*N) (hs : 2 ≤ N)
    (h : ψ ∈ Bose.ground L H t n) (hv : ψ ≠ 0) : n ≤ N := by
  have hd : Bose.Dark t n ψ := h
  by_contra! hn
  exact (overfilled hm hs hn hd.sector hv t).ne'
    ((kinetic_zero t ψ).mpr ((Bose.kernel t ψ).mpr hd.low))

def DefectBound (t : Twist) (N : ℕ) (A : EndC L H) (C : ℝ) : Prop :=
  ∀ n ≤ N, ∀ v ∈ Bose.ground L H t n, |Cooling.val A v| ≤ C*(N-(n:ℝ))*‖v‖^2

theorem DefectBound.kernel (h : DefectBound t N A b) (hm : L*H = 2*N) (hs : 2 ≤ N)
    (ha : Conserves A.toLinearMap) (hv : spinCost t ψ = 0) :
    |Cooling.val A ψ| ≤ b*Box.signed N ψ := by
  change |energy A.toLinearMap ψ| ≤ _
  rw [ha.energy_sum,signed_slices,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => ?_)
  have hn := ground_slice hv n
  by_cases he : slice n ψ = 0
  · rw [he,← debt_energy]
    simp [energy]
  rw [signed_sector N (slice_sector n ψ),← mul_assoc]
  exact h _ (index_le hm hs hn he) _ hn

end FCI.Bose.Spin
