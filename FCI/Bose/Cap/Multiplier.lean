module

public import FCI.Bose.Cap.Slot

/-!
# Quadratic form bound for a two-sided product of shifted words
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Cap
open Canonical Hol
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K n : ℕ}
    {i j : ι} {v w : Ket ι K} {f : ι → ℂ}
variable {p q : Word ι} {s : Config ι K} {c : ℕ} {a : ℝ}

theorem weighted_scalar {u v x y r d A B C : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : x ≤ r*u) (hv : y ≤ r*v)
    (hd : 0 ≤ d) (ha : r^2*d ≤ C*A) (hb : r^2*d ≤ C*B) :
    d*(x*y) ≤ C*(A*u^2 + B*v^2)/2 := by
  have h := mul_le_mul_of_nonneg_left (mul_le_mul hu hv hy (hx.trans hu)) hd
  linarith only [h,mul_le_mul_of_nonneg_right ha (sq_nonneg u),
    mul_le_mul_of_nonneg_right hb (sq_nonneg v),
    mul_nonneg hd (mul_nonneg (sq_nonneg r) (sq_nonneg (u-v)))]

def rebate (a : ℝ) (c : ℕ) (far : Bool) (i : ι) (p q : Word ι) :=
  (touches i p+touches i q)*(tax a*radiusLoss c far)

omit [Fintype ι] in
theorem rebate_nn (a : ℝ) (c : ℕ) (far : Bool) (i : ι) (p q : Word ι) :
    0 ≤ rebate a c far i p q :=
  mul_nonneg (add_nonneg (touches_nn ..) (touches_nn ..))
    (mul_nonneg (tax_nn _) (radiusLoss_nn ..))

theorem weighted (h : Cut a c) (hv : Limited c v) (far : Bool) (i : ι)
    (s : Config ι K) (p q : Word ι) :
    ‖(delta a far i s p q:ℂ) * ⟪lowerWord K p v s,lowerWord K q v s⟫_ℂ‖ ≤
      rebate a c far i p q * (slot a i v (s+jump K p) + slot a i v (s+jump K q))/2 := by
  have hn := div_nonneg (mul_nonneg (rebate_nn a c far i p q)
    (add_nonneg (slot_nn a i v (s+jump K p)) (slot_nn a i v (s+jump K q)))) (by norm_num : (0:ℝ) ≤ 2)
  by_cases hp : amplitude s p = 0
  · rw [lower_at v s p,hp,zero_mul,inner_zero_left,mul_zero,norm_zero]
    exact hn
  by_cases hq : amplitude s q = 0
  · rw [lower_at v s q,hq,zero_mul,inner_zero_right,mul_zero,norm_zero]
    exact hn
  have he := delta_one h far i hq hp
  rw [delta,jumpDiff_symm,add_comm (touches i q)] at he
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (norm_inner_le_norm ..) (abs_nonneg _)).trans
    (weighted_scalar (norm_nonneg _) (norm_nonneg _) (value_le h.pos hv _ p) (value_le h.pos hv _ q)
      (abs_nonneg _) (delta_one h far i hp hq) he)

def correction (a : ℝ) (far : Bool) (i : ι) (v : Ket ι K) (p q : Word ι) :=
  ∑ s, (delta a far i s p q : ℂ) * ⟪lowerWord K p v s,lowerWord K q v s⟫_ℂ

theorem correction_bound (h : Cut a c) (hv : Limited c v) (far : Bool)
    (i : ι) (p q : Word ι) :
    ‖correction a far i v p q‖ ≤ rebate a c far i p q * ledger a i v := by
  refine (norm_sum_le ..).trans ((sum_le_sum (fun s _ => weighted h hv far i s p q)).trans_eq ?_)
  rw [← sum_div,← mul_sum,sum_add_distrib,slot_sum,slot_sum]
  ring

end FCI.Bose.Cap
