module

public import FCI.Bose.Relax.JumpTerms

/-!
# Locality of capped boson cooling
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Relax
open Box Screen Cooling
variable {L H : ℕ} [NeZero L] [NeZero H] {p : Pulse (Chamber L H)} {r M W m s : ℝ}

namespace JumpTerms
variable (b : JumpTerms p r M W)

theorem price_bound (y : Cell L H) :
    (∑ i : b.Idx, ‖b.pieces.b.increment i‖ * exp (4*(r/4)*b.radius i) *
      decay (r/4) (b.center i.1) y) ≤ 2*M^2*W := by
  refine (sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_right (b.bound i) (decay_pos (r/4) (b.center i.1) y).le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (b.price y) (by positivity))
  change (∑ i : Σ j : p.I, (b.terms j).I × (b.terms j).I,
      2*p.a i.1 * (b.fee i.1 i.2.1 * b.fee i.1 i.2.2) *
        decay (r/4) (b.center i.1) y) ≤ _
  rw [Fintype.sum_sigma,mul_sum]
  refine sum_le_sum fun i _ => ?_
  simp only [Fintype.sum_prod_type,← sum_mul,← mul_sum]
  have he : ∑ j, b.fee i j ≤ M := (b.terms i).cost
  have hi := pow_le_pow_left₀ (sum_nonneg fun j _ => b.fee_nn i j) he 2
  rw [sq] at hi
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hi (mul_nonneg (by norm_num) (p.pos i))) (decay_pos ..).le) ?_
  exact le_of_eq (by ring)

theorem moment : LocalMoment b.pieces.b.increment b.pieces.support
    (fun i => b.center i.1) b.radius (r/4) (2*M^2*W) :=
  ⟨div_pos b.pos (by norm_num),mul_nonneg (by positivity) b.nn,
    fun i => ⟨_,b.center_mem i⟩,b.support_bound,b.price_bound⟩

variable {u : Cell L H} {X : Action L H}

theorem approx (b : JumpTerms p r M W) (hm : 1 ≤ m)
    (hx : Supported (sites (inside u m)) 0 X) {R : ℝ} (hR : m ≤ R) (hs : 0 ≤ s) :
    ∃ Y : Action L H, Supported (sites (inside u R)) 0 Y ∧ ‖Y‖ ≤ ‖X‖ ∧
      ‖p.run s X - Y‖ ≤ ‖X‖ * cone (r/4) (2*M^2*W) m R s := by
  refine ⟨evolve (withinOp b.pieces.b.increment b.pieces.support (inside u R)) s X,
    b.pieces.confined (hx.mono (sites_mono (inside_mono hR u))) s,?_,?_⟩
  · exact b.pieces.dynamics.contract _ s hs X
  · exact b.moment.cone b.pieces.dynamics hm (b.pieces.vanishes hx) R hs

end JumpTerms

end FCI.Bose.Relax
