module

public import FCI.Bose.Loss.Depth

/-!
# Uniform error, support and charge loss after a single detection
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Loss
open Box Canonical Cap Hol
variable {L H K k n : ℕ} [NeZero L] [NeZero H] {P : Envelope} {t : Twist}
    {f : Cell L H → ℝ} {x y : Cell L H} {S : Finset (SiteId L H)}
    {r R ε : ℝ} {i j : SiteId L H} {v : Full L H K}
open Screen
variable {a : ℝ} {G : Grid L H k t}
variable {p : Design}

namespace Buffer
variable (b : Buffer p ε)

theorem degree (y : Cell L H) (u : (b.wash y).I) : (b.wash y).degree u ≤ b.chargeCap :=
  ((b.wash y).grade u).trans (Nat.mul_le_mul_left _ (b.count y))

theorem count_branches (y : Cell L H) : Fintype.card (b.wash y).I ≤ b.branches :=
  (b.wash y).card.trans (Nat.pow_le_pow_right (Nat.succ_pos _) (b.count y))

theorem contract (y : Cell L H) (u : (b.wash y).I) (v : p.space L H) :
    ‖(b.wash y).op u v‖ ≤ ‖v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← (b.wash y).law v]
  exact single_le_sum (f:=fun j => ‖(b.wash y).op j v‖^2) (fun _ _ => sq_nonneg _) (mem_univ u)

theorem remove (y : Cell L H) (t : Twist) (v : p.space L H) :
    (∑ u, Cap.fee p.a t ((b.wash y).op u v)) ≤
      after (p.net L H t) p.a y p.R v + ε*‖v‖^2 := by
  have hK : 1 ≤ p.depth := by unfold Design.depth; omega
  have he := (b.wash y).total hK (p.fit L H t) (p.net L H t) p.a v
  have hh := base_cost y p.P.pos (le_add_of_nonneg_right p.nonneg : 1 ≤ 1+p.R) b.pos
  simp_rw [← p.form]
  refine he.trans (add_le_add_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) _)
  exact (mul_le_mul_of_nonneg_left hh
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 6) (expense_nn p.depth p.P))).trans b.limit

end Buffer

end FCI.Bose.Loss
