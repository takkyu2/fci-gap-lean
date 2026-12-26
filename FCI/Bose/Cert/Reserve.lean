module

public import FCI.Bose.Cert.Margins

/-!
# Positive reserve after the spectator occupancies and the one-body metric change
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.EvenCert
open FCI.Cert


def t : ℝ := 19/20
def ratio : ℝ := (3-t)/(4*t)
def tripleCost : ℝ := (3-t)*ratio^13
def quadCost : ℝ := (2-t)/80000*((2-t)/t)^17
def w₃ (z : ℕ) : ℝ := 3/(3-t) * (2*t/(3-t))^z
def w₄ (d r : ℕ) : ℝ := 2/(2-t) * (t/(2-t))^(d-r) * t^r

theorem price_three : 0 ≤ tripleCost ∧ tripleCost ≤ 7/10000 := by
  norm_num [tripleCost,ratio,t]

theorem price_four : 0 ≤ quadCost ∧ quadCost ≤ 73/1000000 := by
  norm_num [quadCost,t]

theorem tri_tail (z : ℕ) (hz : 12 ≤ z) : -signedCoeff z ≤ tripleCost * w₃ z := by
  by_cases h : z = 12
  · rw [h]
    norm_num [signedCoeff,tripleCost,w₃,ratio,t]
  have he : 3*(1/2:ℝ)^z = (3-t)*ratio^z * w₃ z := by
    rw [w₃,mul_mul_mul_comm _ _ (3/(3-t))]
    rw [← mul_pow,show ratio * (2*t/(3-t)) = 1/2 by norm_num [ratio,t]]
    rw [show (3-t)*(3/(3-t)) = 3 by norm_num [t]]
  refine le_trans (b := 3*(1/2:ℝ)^z) ?_ ?_
  · rw [signedCoeff,← mul_neg]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact (neg_le_abs _).trans_eq (by rw [abs_pow]; norm_num)
  rw [he]
  unfold tripleCost
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one ?_ ?_ (show 13 ≤ z by omega)) ?_) ?_ <;>
    norm_num [w₃,ratio,t]

theorem quad_trace {d r : ℕ} (hd : d ≤ 17) (hr : r ≤ d) : 1/40000 ≤ quadCost * w₄ d r := by
  have h : (t/(2-t))^17 ≤ (t/(2-t))^(d-r) * t^r := by
    calc
      _ ≤ (t/(2-t))^d := pow_le_pow_of_le_one (by norm_num [t]) (by norm_num [t]) hd
      _ = (t/(2-t))^(d-r) * (t/(2-t))^r := by rw [← pow_add,Nat.sub_add_cancel hr]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by norm_num [t]) (by norm_num [t]) r) (by unfold t; positivity)
  rw [w₄,mul_assoc (2/(2-t)),← mul_assoc]
  exact le_trans (b := quadCost * (2/(2-t)) * (t/(2-t))^17)
    (by norm_num [quadCost,t]) (mul_le_mul_of_nonneg_left h
      (mul_nonneg price_four.1 (by norm_num [t] : 0 ≤ 2/(2-t))))

/-- H and Q are the contact and double-contact energies. N is a local
upper bound on the weighted double contact, in units of Q. -/
theorem reserve {H Q N X T S₃ S₄ : ℝ} (hp : 0 ≤ H) (hn : 0 ≤ N)
    (ht : 999/1000*H ≤ T)
    (h₃ : S₃ ≤ 21*H+6/5*N) (h₄ : S₄ ≤ 880*H+70*N)
    (hx : 0 ≤ acc rows ellPrice * H + X + tripleCost*S₃ + quadCost*S₄ + 9/10*N) :
    1/25 * H + Q - 3/4 * N ≤ Q + 58/100*T + 79/100*X := by
  have h₁ := mul_le_mul_of_nonneg_right ellPrice_bound.le hp
  have h₂ := (mul_le_mul_of_nonneg_left h₃ price_three.1).trans
    (mul_le_mul_of_nonneg_right price_three.2 (by positivity))
  have h₅ := (mul_le_mul_of_nonneg_left h₄ price_four.1).trans
    (mul_le_mul_of_nonneg_right price_four.2 (by positivity))
  linarith only [hp,hn,ht,hx,h₁,h₂,h₅]

end FCI.EvenCert
