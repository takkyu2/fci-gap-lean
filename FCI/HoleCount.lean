module

public import FCI.PinSplit

/-!
# A polynomial bound with the torus exclusion count as prefactor
-/

@[expose] public section
noncomputable section
namespace FCI.Box

def holeCount : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n+1, d => (n+1+d).choose (n+1) + 2*(n+d).choose n

theorem holeCount_zero (n : ℕ) : holeCount (n+1) 0 = 3 := by
  simp [holeCount]

theorem holeCount_step (n d : ℕ) :
    holeCount n (d+1) + holeCount (n+1) d = holeCount (n+1) (d+1) := by
  cases n with
  | zero => simp [holeCount]; omega
  | succ n =>
    simp only [holeCount,← Nat.add_assoc]
    rw [Nat.choose_succ_succ (n+1+1+d) (n+1),
      Nat.choose_succ_succ (n+1+d) n,show n+1+d = n+d+1 by omega,
      show n+1+1+d = n+d+1+1 by omega]
    have h := Nat.choose_succ_succ (n+d+1) n
    simp only [Nat.succ_eq_add_one] at h ⊢
    omega

theorem holeCount_exact (n d : ℕ) :
    holeCount n (d+1) * (d+1) = (3*n+(d+1)) * (n+d).choose n := by
  cases n with
  | zero => simp [holeCount]
  | succ n =>
    have h₁ := Nat.choose_mul_succ_eq (n+1+d) (n+1)
    rw [show n+1+d+1-(n+1) = d+1 by omega] at h₁
    have h₂ := Nat.choose_succ_right_eq (n+1+d) n
    rw [show n+1+d-n = d+1 by omega] at h₂
    rw [holeCount,← Nat.add_assoc,add_mul,mul_assoc 2,
      show n+(d+1) = n+1+d by omega,← h₁,← h₂]
    ring

theorem holeCount_poly (n d : ℕ) : holeCount n (d+1) ≤ (3*n+(d+1))^(d+1) := by
  calc
    _ ≤ holeCount n (d+1) * (d+1) := Nat.le_mul_of_pos_right _ (by omega)
    _ = (3*n+(d+1)) * (n+d).choose d := by rw [holeCount_exact,Nat.choose_symm_add]
    _ ≤ (3*n+(d+1)) * (3*n+(d+1))^d :=
      Nat.mul_le_mul_left _ ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _))
    _ = _ := (pow_succ' _ _).symm

end FCI.Box
