module

public import FCI.Pulse
public import FCI.WashCharge

/-!
# The cooling jumps on the two-orbital Fock space

Each outcome consists of a detection at a sampled point and a finite
local removal in its neighbourhood. The rate is exactly the auxiliary
operator, even at particle numbers far below one third.
-/

@[expose] public section
noncomputable section
open Finset
open scoped InnerProductSpace
namespace FCI.Box
open Cooling Fock

variable {L H : ℕ} [NeZero L] [NeZero H] {t : Twist} {R K B ε : ℝ}

structure Bath (L H : ℕ) [NeZero L] [NeZero H] (t : Twist) (R K B ε : ℝ) where
  atoms : ∀ (x : Cell L H) (i : Kind), Atoms t x i
  wash : ∀ x : Cell L H, Wash x R K B ε

namespace Bath

variable (b : Bath L H t R K B ε)

abbrev Idx := Σ x : Cell L H, Σ i : Kind, (b.atoms x i).I × (b.wash x).J

def channel : Pulse (Space L H) where
  I := b.Idx
  finite := inferInstanceAs (Fintype b.Idx)
  a j := (b.atoms j.1 j.2.1).price j.2.2.1
  pos _ := Atoms.price_nn ..
  op j := LinearMap.toContinuousLinearMap (((b.wash j.1).op j.2.2.2).comp
    (word (eventRows t j.1 j.2.1 ((b.atoms j.1 j.2.1).z j.2.2.1))))

theorem sum_rule (f : Space L H → Space L H → ℝ) (v w : Space L H) :
    ∑ j, b.channel.a j * f (b.channel.op j v) (b.channel.op j w) =
    ∑ x, ∑ i, ∑ j, (b.atoms x i).price j * ∑ k,
      f ((b.wash x).op k (hit t x i ((b.atoms x i).z j) v))
        ((b.wash x).op k (hit t x i ((b.atoms x i).z j) w)) := by
  change ∑ j : b.Idx, b.channel.a j * f (b.channel.op j v) (b.channel.op j w) = _
  simp only [Idx,Fintype.sum_sigma,Fintype.sum_prod_type,mul_sum]
  rfl

theorem gain_rule (A : EndC L H) (v : Space L H) :
    val (b.channel.gain A) v =
    ∑ x, ∑ i, ∑ j, (b.atoms x i).price j * ∑ k,
      val A ((b.wash x).op k (hit t x i ((b.atoms x i).z j) v)) := by
  rw [Pulse.gain_val]
  exact b.sum_rule (fun w _ => val A w) v v

theorem rate_re (v w : Space L H) :
    (⟪v,b.channel.rate w⟫_ℂ).re = (⟪v,auxOp L H t w⟫_ℂ).re := by
  simp only [Pulse.rate_inner,Complex.re_sum,Complex.re_ofReal_mul]
  rw [b.sum_rule (fun v w => (⟪v,w⟫_ℂ).re)]
  simp only [Wash.inner_re,Atoms.rate_re,auxOp,localOp,LinearMap.sum_apply,inner_sum,Complex.re_sum]

theorem rate_apply (w : Space L H) : b.channel.rate w = auxOp L H t w := by
  let v := b.channel.rate w - auxOp L H t w
  have he : ‖v‖^2 = 0 := by
    refine (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) v).trans ?_
    change (⟪v,b.channel.rate w-auxOp L H t w⟫_ℂ).re = 0
    rw [inner_sub_right,Complex.sub_re,b.rate_re,sub_self]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp he))

theorem rate_val (v : Space L H) : val b.channel.rate v = aux t v := by
  rw [Cooling.val,b.rate_apply,← aux_energy,energy]

end Bath
end FCI.Box
