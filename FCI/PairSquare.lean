module

public import FCI.MixedDetection

/-!
# An exact reduction to the differentiated pair alone

Only the near part of normal-ordered terms with an upper-band hit
is discarded, and those terms are manifestly nonnegative.
-/

@[expose] public section
noncomputable section
open Finset
open scoped InnerProductSpace
namespace FCI.Box
open Fock _root_.FCI.Frame

variable {L H : ℕ} [NeZero L] [NeZero H] {t : Twist} {γ R : ℝ}

def PairSquare (L H : ℕ) [NeZero L] [NeZero H] (t : Twist) (R γ : ℝ) :=
  ∀ v : Space L H, γ * contact t v + pairRetained t R v ≤ ‖pairOp L H t v‖^2

theorem retained_bound (t : Twist) (R : ℝ) (v : Space L H) :
    retained t R v ≤ pairRetained t R v + 2 * (⟪pairOp L H t v,high L H t v⟫_ℂ).re +
      (‖high L H t v‖^2 - excessCost t v) := by
  have he : retained t R v ≤ (pairRetained t R v + ∑ x, crossCell t x v) +
      ∑ i, aux t (mode ((1-lower L H t) i) v) := by
    rw [retained,pairRetained,Fintype.sum_prod_type (fun i =>
      aux t (mode ((1-lower L H t) i) v)),← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    rw [Fintype.sum_option]
    exact add_le_add (distant_pair ..) (sum_le_sum fun i _ => distant_single ..)
  rw [pair_high,cross_count,high,(lower_proj t).compl.square]
  simp only [aux,sum_add_distrib,cross_count,excessCost] at he
  unfold excessCost
  linarith only [he]

theorem PairSquare.full (h : PairSquare L H t R γ) (hg : γ ≤ 1) : FarSquare L H t R γ := by
  intro v
  rw [aux_decompose,LinearMap.add_apply,norm_add_sq (𝕜 := ℂ),aux]
  change _ ≤ _ + 2 * (⟪pairOp L H t v,high L H t v⟫_ℂ).re + _
  linarith only [retained_bound t R v,h v,mul_le_of_le_one_left (upper_nn t v) hg]

def PairBound (A m₀ : ℕ) (R γ : ℝ) :=
  ∀ m ≥ m₀, ∀ L H N [NeZero L] [NeZero H], Region A m L H N →
    ∀ t : Twist, PairSquare L H t R γ

theorem PairBound.full {A m₀ : ℕ} (h : PairBound A m₀ R γ) (hg : γ ≤ 1) :
    SquareBound A m₀ R γ := fun m hm L H N _ _ hw t => (h m hm L H N hw t).full hg

end FCI.Box
