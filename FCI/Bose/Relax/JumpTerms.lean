module

public import FCI.Bose.Relax.RadialTerms

/-!
# From jump expansions to an interaction moment
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Relax
open Box Screen Cooling
variable {L H : ℕ} [NeZero L] [NeZero H]

structure JumpTerms (p : Pulse (Chamber L H)) (r M W : ℝ) where
  pos : 0 < r
  nn : 0 ≤ W
  center : p.I → Cell L H
  grade : p.I → ℤ
  terms : ∀ i, RadialTerms (center i) r (grade i) M (p.op i)
  price : ∀ y, (∑ i, p.a i * decay (r/4) (center i) y) ≤ W

namespace JumpTerms
variable {p : Pulse (Chamber L H)} {r M W : ℝ} (b : JumpTerms p r M W)

def pieces : LocalPieces p where
  b := ⟨fun i => (b.terms i).I,fun _ => inferInstance,fun i => (b.terms i).op,
    fun i => (b.terms i).total⟩
  area i j := inside (b.center i) ((b.terms i).ρ j)
  d := b.grade
  body i j := (b.terms i).supported j

abbrev Idx := b.pieces.b.Index

def radius (i : b.Idx) := (b.terms i.1).ρ i.2.1 + (b.terms i.1).ρ i.2.2

theorem center_mem (i : b.Idx) : b.center i.1 ∈ b.pieces.support i :=
  mem_union_left _ (inside_center ((b.terms i.1).nn i.2.1) _)

theorem support_bound (i : b.Idx) (z : Cell L H) (hz : z ∈ b.pieces.support i) :
    sep (b.center i.1) z ≤ b.radius i := by
  rcases mem_union.mp hz with hz|hz
  · exact (mem_filter.mp hz).2.trans (le_add_of_nonneg_right ((b.terms i.1).nn _))
  · exact (mem_filter.mp hz).2.trans (le_add_of_nonneg_left ((b.terms i.1).nn _))

def fee (i : p.I) (j : (b.terms i).I) :=
  ‖(b.terms i).op j‖ * exp (r*(b.terms i).ρ j)

theorem fee_nn (i : p.I) (j : (b.terms i).I) : 0 ≤ b.fee i j :=
  mul_nonneg (norm_nonneg _) (exp_pos _).le

theorem bound (i : b.Idx) :
    ‖b.pieces.b.increment i‖ * exp (4*(r/4)*b.radius i) ≤
      2*p.a i.1 * (b.fee i.1 i.2.1 * b.fee i.1 i.2.2) := by
  refine (mul_le_mul_of_nonneg_right (b.pieces.b.norm_increment i) (exp_pos _).le).trans_eq ?_
  rw [show 4*(r/4) = r by ring,radius,mul_add,exp_add]
  change p.a i.1 * (2*‖(b.terms i.1).op i.2.1‖*‖(b.terms i.1).op i.2.2‖) * _ = _
  unfold fee
  ring

end JumpTerms

end FCI.Bose.Relax
