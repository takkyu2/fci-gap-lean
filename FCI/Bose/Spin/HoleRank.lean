module

public import FCI.Bose.Spin.PinRank

/-!
# At most three powers of the volume for each missing spin boson
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Box _root_.FCI.Frame Fock
variable {L H n : ℕ} {θ : Twist} {α : Type} {t : α → ℂ} {b : α → ℕ}

theorem simple_volume {m d V : ℕ} (hm : 2*m ≤ V) (hd : 0 < d) :
    m^d*(2*V) ≤ V^(d+1) := by
  have hi : 2 ≤ 2^d := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hd
  rw [← mul_assoc,pow_succ]
  apply Nat.mul_le_mul_right
  rw [mul_comm]
  exact (Nat.mul_le_mul_right _ hi).trans (by rw [← mul_pow]; exact Nat.pow_le_pow_left hm d)

variable [NeZero L] [NeZero H]

theorem ground_holes (θ : Twist) {N n : ℕ} (hm : L*H = 2*N) (hn : n < N) :
    finrank ℂ (Bose.ground L H θ n) ≤ (L*H)^(3*(N-n)) := by
  let t : Empty → ℂ := Empty.elim
  let b : Empty → ℕ := Empty.elim
  have he : Bose.ground L H θ n ≤ pinSpace L H θ n t b :=
    fun _ hv => ⟨hv,by intro i; cases i⟩
  refine le_trans (Submodule.finrank_mono he) ?_
  have hp : 0 < L*H := by omega
  cases n with
  | zero => exact (pin_vacuum ..).trans (Nat.one_le_pow _ _ hp)
  | succ n =>
    have hs : 2*(n+1)+2*(N-(n+1))+∑ i, b i = L*H := by
      simp only [Fintype.sum_empty,add_zero]
      omega
    refine (pin_count θ n (2*(N-(n+1))) (t:=t) (by intro i; cases i)
      (by intro i; cases i) hs).trans ?_
    exact (simple_volume (by omega : 2*(n+1) ≤ L*H) (by omega)).trans
      (Nat.pow_le_pow_right hp (by omega))

end FCI.Bose.Spin
