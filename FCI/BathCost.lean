module

public import FCI.Bath
public import FCI.AuxFloor

/-!
# The dissipation estimates at time zero, for arbitrary physical input
-/

@[expose] public section
noncomputable section
open Finset
open scoped InnerProductSpace
namespace FCI.Box
open Cooling Fock

variable {L H : ℕ} [NeZero L] [NeZero H] {x : Cell L H} {t : Twist} {i : Kind}
  {R K B ε γ : ℝ}

def costOp (L H N : ℕ) : EndC L H := LinearMap.toContinuousLinearMap (debt L H N)

omit [NeZero L] [NeZero H] in
theorem costOp_val (N : ℕ) (v : Space L H) : Cooling.val (costOp L H N) v = signed N v :=
  debt_energy N v

omit [NeZero L] [NeZero H] in
theorem energy_pieces (t : Twist) (v : Space L H) :
    ∑ x, ∑ i, energy (piece t x i) v = energy (auxOp L H t) v := by
  simp only [energy,auxOp,localOp,LinearMap.sum_apply,inner_sum,Complex.re_sum]

theorem Wash.cool (q : Wash x R K B ε) (p : Atoms t x i) (v : Space L H) :
    ∑ j, p.price j * ∑ k, aux t (q.op k (hit t x i (p.z j) v)) ≤
       distant t x R i v + ε * energy (piece t x i) v := by
  have h := sum_le_sum (s := univ) fun j _ => mul_le_mul_of_nonneg_left
    (q.remove.energy t (hit t x i (p.z j) v)) (p.price_nn j)
  simp only [mul_add,sum_add_distrib,p.distant] at h
  simp_rw [mul_left_comm (p.price _) ε,← mul_sum,p.energy] at h
  exact h

theorem Wash.charge_interval (q : Wash x R K B ε) (p : Atoms t x i) (N : ℕ) (v : Space L H) :
    (∑ j, p.price j * ∑ k, signed N (q.op k (hit t x i (p.z j) v))) ∈
      Set.Icc (⟪v,piece t x i (debt L H N v)⟫_ℂ).re
        ((⟪v,piece t x i (debt L H N v)⟫_ℂ).re + (K+2)*energy (piece t x i) v) := by
  simp only [Set.mem_Icc,← p.rate_re,← p.energy,mul_sum _ _ (K+2),← sum_add_distrib]
  constructor
  · exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      ((hit_debt_lower ..).trans (q.increases _ _)) (p.price_nn j)
  refine sum_le_sum fun j _ => ?_
  rw [mul_left_comm (K+2) (p.price j),← mul_add]
  apply mul_le_mul_of_nonneg_left _ (p.price_nn j)
  refine (q.remove.charge N _).trans ?_
  linarith only [debt_hit N t x i (p.z j) v]

namespace Bath

variable (b : Bath L H t R K B ε)

theorem dissipation (h : FarSquare L H t R γ) (v : Space L H) :
    Cooling.val (b.channel.gen b.channel.rate) v ≤ -(γ-ε)*aux t v := by
  have he : Cooling.val (b.channel.gain b.channel.rate) v ≤ retained t R v + ε * aux t v := by
    rw [b.gain_rule,retained,← aux_energy,← energy_pieces]
    simp only [b.rate_val,mul_sum _ _ ε,← sum_add_distrib]
    exact sum_le_sum fun x _ => sum_le_sum fun i _ => (b.wash x).cool (b.atoms x i) v
  rw [Pulse.gen_rate,b.rate_apply]
  linarith only [he,h v]

theorem loss (N : ℕ) (v : Space L H) :
    Cooling.val (b.channel.gen (costOp L H N)) v ∈ Set.Icc 0 ((K+2)*aux t v) := by
  rw [b.channel.gen_val (costOp L H N) (fun v w => debt_symm v w),b.gain_rule,b.rate_apply]
  change _ - (⟪v,auxOp L H t (debt L H N v)⟫_ℂ).re ∈ _
  rw [Set.mem_Icc,sub_nonneg,sub_le_iff_le_add',← aux_energy,← energy_pieces]
  simp only [costOp_val,auxOp,localOp,LinearMap.sum_apply,inner_sum,Complex.re_sum,
    mul_sum _ _ (K+2),← sum_add_distrib]
  exact ⟨sum_le_sum fun x _ => sum_le_sum fun i _ =>
      ((b.wash x).charge_interval (b.atoms x i) N v).1,
    sum_le_sum fun x _ => sum_le_sum fun i _ =>
      ((b.wash x).charge_interval (b.atoms x i) N v).2⟩

end Bath
end FCI.Box
