module

public import FCI.ThreeExchange
public import FCI.RelativeThree
public import FCI.ExchangeDifferentials

/-!
# Only the relative displacement remains in the exchange integral
-/

@[expose] public section
noncomputable section
open Real MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Hol
open Radial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def exchangeForm (F : ℂ → E) (u : ℂ) :=
  (bell (4/3) u:ℂ) * ((4/3:ℂ)*⟪F (-u),F u⟫_ℂ +
    ⟪covDeriv F (-u),covDeriv F u⟫_ℂ)

theorem center_cancel (u : ℂ) :
    (bell 2 u:ℂ) * center u (conj u) 0 = (bell (4/3) u:ℂ) := by
  rw [center,bell,bell,Complex.ofReal_exp,Complex.ofReal_exp,← Complex.exp_add,
    ← Complex.normSq_eq_norm_sq]
  congr 1
  rw [Complex.ofReal_mul,Complex.ofReal_mul,← Complex.mul_conj]
  push_cast
  ring

end FCI.Hol

namespace FCI.Box
open _root_.FCI.Frame Radial Hol

variable {L H m : ℕ} (t : Deformation) (v : Space L H)

theorem tri_norm (s a x : ℂ) :
    ‖tri t v s a x‖^2 = exp (2*‖s‖^2 + ‖a‖^2) *
      ‖dressed L H t (x+a) 0 (bn t v (x+s))‖^2 := by
  rw [tri,dressed_zero,bn,map_smul,norm_smul,norm_mul,norm_pow,mul_pow _ _ 2,
    mul_pow _ _ 2,amplitude_sq,amplitude_sq,norm_smul,norm_smul,norm_pow,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (env_pos _),abs_of_pos (env_pos _),exp_add,show exp (2*‖s‖^2) =
      exp (‖s‖^2)^2 by rw [two_mul,exp_add,← sq]]
  ring

variable [NeZero L] [NeZero H]

theorem tri_norm_le (hl : m ≤ L) (hh : m ≤ H) (s a : ℂ) :
    ‖triVec t v s a‖^2 ≤ exp (2*‖s‖^2 + ‖a‖^2) * (1+windingError m 0 0) *
      ∫ x in tile L H 0, mDensity t v x := by
  rw [triVec,pack_norm L H (tri_cont ..),← tile_shift L H (f := mDensity t v)
    (mDensity_periodic t v) s,← integral_const_mul]
  apply integral_mono (((tri_cont t v s a).norm.pow 2).continuousOn.integrableOn_compact (compact_tile ..))
    ((continuous_const.mul ((mDensity_continuous t v).comp
      (continuous_id.add_const s))).continuousOn.integrableOn_compact (compact_tile ..))
  intro x
  simp only [Pi.pow_apply,Pi.mul_apply,Function.comp_apply,id_eq]
  rw [tri_norm,mul_assoc,← bn_density]
  exact mul_le_mul_of_nonneg_left (by
    simpa only [Nat.factorial_zero,Nat.cast_one] using
      dressed_norm t hl hh (x+a) 0 (bn t v (x+s))) (exp_pos _).le

theorem fThree_bound (hl : m ≤ L) (hh : m ≤ H) (u : ℂ) :
    ‖fThree t v u‖^2 ≤ exp (2/3*‖u‖^2) * (1+windingError m 0 0) *
      ∫ x in tile L H 0, mDensity t v x := by
  have h := tri_norm_le t v hl hh (u/3) (-2*u/3)
  rw [fThree_eq]
  exact h.trans_eq (by
    rw [norm_div,norm_div,norm_mul,norm_neg]
    norm_num
    ring_nf
    simp)

theorem exchange_relative (u : ℂ) :
    averagedSingle t v u = exchangeForm (fThree t v) u := by
  have hs : Splits u (triVec t v 0) (triVec t v u) (fThree t v) := by
    intro a b
    rw [triVec_inner,map_zero,mul_zero,zero_add,zero_sub,center]
  rw [averaged_translated,hs.both (fThree_diff t v) (triVec_deriv t v 0 u)
    (triVec_deriv t v u 0),← mul_assoc,center_cancel,exchangeForm]

theorem singleCost_relative :
    singleCost t v = -((pairWeight:ℂ)^2 * ∫ u, exchangeForm (fThree t v) u).re := by
  rw [singleCost_plane,← funext (exchange_relative t v)]
  rfl

end FCI.Box
