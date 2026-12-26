module

public import FCI.ExpScale

/-!
# Balancing the number of edges against their errors
-/

@[expose] public section
noncomputable section
open Filter Real
namespace FCI.Box.Mesh

variable {m a B D b d K : ℝ}

theorem balance (hk : exp (2*a*m) ≤ K) (hk' : K ≤ 2*exp (2*a*m))
    (hd : d ≤ D*m^3*exp (-(4*a)*m)) (hb : b*K ≤ B*m^7)
    (hn : 0 ≤ b) (hp : 0 ≤ D) (hm : 0 ≤ m)
    (h₁ : 4*B*m^7 ≤ exp (2*a*m)) (h₂ : 800000*D*m^3 ≤ exp (a*m))
    (h₃ : 960000*B^2*m^14 ≤ exp (a*m)) :
    b ≤ 1/4 ∧ 20000*K*(10*d+24*b^2) ≤ exp (-a*m) := by
  have hK := (exp_pos _).trans_le hk
  have he : exp (2*a*m)*exp (-(4*a)*m)*exp (2*a*m) = 1 := by
    rw [← exp_add,← exp_add,show 2*a*m+-(4*a)*m+2*a*m = 0 by ring,exp_zero]
  have hx : K*d*exp (2*a*m) ≤ 2*D*m^3 := by
    have ht := mul_le_mul_of_nonneg_left hd hK.le
    refine (mul_le_mul_of_nonneg_right (ht.trans (mul_le_mul_of_nonneg_right hk'
      (by positivity))) (exp_pos _).le).trans_eq ?_
    linear_combination 2*D*m^3*he
  have hy : K*b^2*exp (2*a*m) ≤ B^2*m^14 := by
    have ht := pow_le_pow_left₀ (mul_nonneg hn hK.le) hb 2
    linarith only [ht,mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ K*b^2)]
  constructor
  · apply le_of_mul_le_mul_right _ hK
    linarith only [h₁,hk,hb]
  · apply le_of_mul_le_mul_right _ (exp_pos (2*a*m))
    rw [← exp_add,show -a*m+2*a*m = a*m by ring]
    linarith only [hx,hy,h₂,h₃]

def grid (a m : ℝ) := ⌈exp (2*a*m)⌉₊

theorem grid_bounds (ha : 0 < a) (hm : 0 < m) :
    2 ≤ grid a m ∧ exp (2*a*m) ≤ (grid a m:ℝ) ∧ (grid a m:ℝ) ≤ 2*exp (2*a*m) := by
  have hi : 1 < exp (2*a*m) := one_lt_exp_iff.mpr (by positivity)
  have he : exp (2*a*m) ≤ (grid a m:ℝ) := Nat.le_ceil _
  have ht : 1 < grid a m := by exact_mod_cast hi.trans_le he
  have hu : (grid a m:ℝ) < exp (2*a*m)+1 := Nat.ceil_lt_add_one (exp_pos _).le
  exact ⟨ht,he,by linarith only [hu,hi]⟩

end FCI.Box.Mesh
