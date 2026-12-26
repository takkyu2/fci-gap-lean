module

public import FCI.LocalRemoval
public import FCI.AtomValue

/-!
# A removal step increments the missing charge by a controlled amount
-/

@[expose] public section
noncomputable section
open Finset
open scoped InnerProductSpace
namespace FCI.Box
open Fock

variable {L H : ℕ} [NeZero L] [NeZero H] {x : Cell L H} {R K B ε : ℝ}

theorem Wash.inner_re (q : Wash x R K B ε) (v w : Space L H) :
    ∑ j, (⟪q.op j v,q.op j w⟫_ℂ).re = (⟪v,w⟫_ℂ).re := by
  have he := q.remove.norm (v+w)
  simp only [map_add,norm_add_sq (𝕜 := ℂ),sum_add_distrib,← mul_sum,q.remove.norm] at he
  change ∑ j, RCLike.re ⟪q.op j v,q.op j w⟫_ℂ = RCLike.re ⟪v,w⟫_ℂ
  linarith

omit [NeZero L] [NeZero H] in
theorem grade_debt {S : Finset (Orb (Cell L H))} {d : ℤ} {A : Op (Orb (Cell L H))}
    (h : Body S d A) (N : ℕ) (v : Space L H) :
    debt L H N (A v) = A (debt L H N v) + (d:ℂ) • A v := by
  simp only [debt,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,map_sub,map_smul,
    h.charge_rule]
  abel

theorem Wash.increases (q : Wash x R K B ε) (N : ℕ) (v : Space L H) :
    signed N v ≤ ∑ j, signed N (q.op j v) := by
  rw [← debt_energy,energy,← q.inner_re]
  refine sum_le_sum fun j _ => ?_
  rw [← debt_energy,energy,grade_debt (q.localOp j),inner_add_right,Complex.add_re,inner_smul_right]
  apply le_add_of_nonneg_right
  rw [← Complex.ofReal_intCast,Complex.re_ofReal_mul]
  exact mul_nonneg (by exact_mod_cast q.grade j)
    ((sq_nonneg _).trans_eq (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (q.op j v)))

omit [NeZero L] [NeZero H] in
theorem hit_debt_lower (N : ℕ) (t : Twist) (x : Cell L H) (i : Kind) (z : ℂ) (v : Space L H) :
    (⟪hit t x i z v,hit t x i z (debt L H N v)⟫_ℂ).re ≤ signed N (hit t x i z v) := by
  let fs := eventRows t x i z
  have he : debt L H N (word fs v) =
      word fs (debt L H N v) + (fs.length:ℂ) • word fs v := by
    simp only [debt,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,map_sub,map_smul,
      lower_word]
    abel
  rw [← debt_energy,energy]
  change _ ≤ (⟪word fs v,debt L H N (word fs v)⟫_ℂ).re
  rw [he,inner_add_right,Complex.add_re,inner_smul_right,nat_re]
  exact le_add_of_nonneg_right (by positivity)

end FCI.Box
