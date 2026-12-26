module

public import FCI.GuardValue
public import FCI.SparseAlternative

/-!
# One square host at a polynomial scale, with enough labels and controlled log volume
-/

@[expose] public section
noncomputable section
open Real Finset
namespace FCI.Box.Dense
open Cooling Fock Screen Patch Motion Routing


set_option exponentiation.threshold 12000

variable {B W D j : ℕ} {τ : ℝ}

structure Host (B W D j : ℕ) (τ : ℝ) : Prop where
  scale : W = B^2
  large : 32768 ≤ B
  fits : Motion.Fits D D (W^2)
  positive : 1 ≤ j
  info : log ((D:ℝ)*D) ≤ 10000*j
  fee : 3*Signal.fee j (Fin W) ≤ τ^2/12

theorem host (hb : 32768 ≤ B) (hj : B = 2^j) (ht : 36/τ^2 ≤ (B:ℝ)) (hp : 0 < τ) :
    ∃ W D J : ℕ, 0 < D ∧ D*D = 3*J ∧ Host B W D j τ := by
  let W := B^2
  let D := 384*(W^2)^1024
  have h : 0 < B := by omega
  have hW : 0 < W := by unfold W; positivity
  have hD : 0 < D := by unfold D; positivity
  refine ⟨W,D,128*(W^2)^1024*D,hD,?_,rfl,hb,?_,?_,?_,?_⟩
  · unfold D; ring
  · exact ⟨by positivity,by unfold D; omega,by unfold D; omega⟩
  · by_contra! hz
    obtain rfl : j = 0 := by omega
    norm_num at hj
    omega
  · have hs : D ≤ B^4097 := by
      unfold D W
      rw [← pow_mul,← pow_mul,pow_succ' B 4096]
      exact Nat.mul_le_mul_right _ (by omega)
    have hx : (D:ℝ)*D ≤ ((2:ℝ)^j)^8194 := by
      exact_mod_cast (Nat.mul_le_mul hs hs).trans_eq (show B^4097*B^4097 = ((2:ℕ)^j)^8194 by
        rw [← pow_add,hj])
    have hh := log_le_log (by positivity : 0 < (D:ℝ)*D) hx
    rw [log_pow,log_pow] at hh
    norm_num at hh
    have hi : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [hh,mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α := ℝ) j),
      Nat.cast_nonneg (α := ℝ) j]
  · have hj' : (2:ℝ)^j = B := by exact_mod_cast hj.symm
    rw [Signal.fee,Fintype.card_fin,hj',show W = B^2 from rfl,Nat.cast_pow]
    rw [div_le_iff₀ (by positivity)] at ht
    field_simp
    linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg B)]

end FCI.Box.Dense
