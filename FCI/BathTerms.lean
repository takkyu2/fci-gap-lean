module

public import FCI.JumpTerms
public import FCI.ModeTerms
public import FCI.BathCost

/-!
# Uniform exponential moments for the actual two-orbital jumps
-/

@[expose] public section
noncomputable section
open Real Finset
namespace FCI.Box
open Cooling Screen Fock

variable {L H : ℕ} [NeZero L] [NeZero H] {P : Envelope} {t : Twist}
  {R K B ε r : ℝ} {x : Cell L H} {fs : Word L H}

def Active.terms (h : Active P x x fs) :
    RadialTerms x P.r (fs.length:ℤ) (P.M^4) (boundedOp (word fs)) :=
  (word_terms P x fs (fun f hf => (h.rows f hf).elim id id)).mono
    (pow_le_pow_right₀ P.Mge h.length)

def Wash.terms (w : Wash x R K B ε) (hB : 0 ≤ B) (r : ℝ) (i : w.J) :
    RadialTerms x r (w.d i) (1*exp (r*B)) (boundedOp (w.op i)) :=
  RadialTerms.single x r hB (w.localOp i)
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      rw [one_mul]
      exact w.contract i v)

namespace Bath
variable (b : Bath L H t R K B ε)

theorem total_price (x : Cell L H) :
    (∑ i, ∑ j : (b.atoms x i).I × (b.wash x).J, (b.atoms x i).price j.1) ≤ 6*2^⌈K⌉₊ := by
  have he (i : Kind) :
      (∑ j : (b.atoms x i).I × (b.wash x).J, (b.atoms x i).price j.1) ≤ 2^⌈K⌉₊ * 2 := by
    simp only [Fintype.sum_prod_type,sum_const,card_univ,nsmul_eq_mul,← mul_sum]
    have hc : (Fintype.card (b.wash x).J : ℝ) ≤ 2^⌈K⌉₊ := by exact_mod_cast (b.wash x).card
    exact mul_le_mul hc (b.atoms x i).bound
      (sum_nonneg fun j _ => (b.atoms x i).price_nn j) (by positivity)
  refine (sum_le_sum (s := univ) fun i _ => he i).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,show Fintype.card Kind = 3 by decide]
  push_cast
  ring

theorem prices (hr : 0 < r) (y : Cell L H) :
    (∑ i : b.Idx, b.channel.a i * decay r i.1 y) ≤ 6*2^⌈K⌉₊*volumeSum r := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (decay_back hr y) (by positivity))
  rw [mul_sum]
  simp only [Idx,Fintype.sum_sigma,← sum_mul]
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (b.total_price x) (decay_pos ..).le

def terms (hB : 0 ≤ B) (hp : Instrument P) :
    JumpTerms b.channel P.r (1*exp (P.r*B)*P.M^4) (6*2^⌈K⌉₊*volumeSum (P.r/4)) where
  pos := P.pos
  nn := mul_nonneg (by positivity) (volumeSum_pos _)
  center i := i.1
  grade i := (b.wash i.1).d i.2.2.2 +
    ((eventRows t i.1 i.2.1 ((b.atoms i.1 i.2.1).z i.2.2.1)).length:ℤ)
  terms i := ((b.wash i.1).terms hB P.r i.2.2.2).product
    (hp.localize t i.1 i.2.1 _ ((b.atoms i.1 i.2.1).inside i.2.2.1)).terms
  price := b.prices (div_pos P.pos (by norm_num))

end Bath
end FCI.Box
