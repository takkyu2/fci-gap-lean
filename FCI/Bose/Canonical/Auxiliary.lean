module

public import FCI.Bose.Canonical.Decouple
public import FCI.Bose.Canonical.Operator

/-!
# Uniform lower bound on the square for lower-band contact plus upper-band number
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Twist} {x y z u : ℂ}
variable {v : Full L H K}
open Matrix


def combined (L H K : ℕ) (t : Twist) : Act (SiteId L H) K :=
  interaction L H K t + number K (upper L H t)

def cost (t : Twist) (v : Full L H K) := contact t v + countQ (upper L H t) v

theorem cost_nn (t : Twist) (v : Full L H K) : 0 ≤ cost t v :=
  add_nonneg (contact_nn ..) (countQ_nn ..)

theorem combined_symm (t : Twist) : (combined L H K t).IsSymmetric :=
  (interaction_symm t).add (number_symm _)

theorem combined_apply (t : Twist) (v : Full L H K) :
    combined L H K t v = fullOp t v + number K (upper L H t) v := rfl

theorem combined_ip (t : Twist) (v : Full L H K) :
    ip v (combined L H K t v) = cost t v := by
  rw [combined_apply,ip,inner_add_right,Complex.add_re,cost,← full_diag,← number_ip]
  rfl

theorem Below.combined (hv : Below (n+2) v) (t : Twist) :
    Below (n+2) (Canonical.combined L H K t v) :=
  (slab ..).add_mem (Below.interaction t _ hv) (hv.number _)

theorem cross_nn [NeZero L] [NeZero H] (t : Twist) (hv : Below n v) (hk : n < K) :
    0 ≤ ip (fullOp t v) (number K (upper L H t) v) := by
  rw [ip_swap,full_ip]
  refine mul_nonneg weight_pos.le (setIntegral_nonneg (compact_dom ..).measurableSet fun x _ => ?_)
  rw [remove_number t x hv hk,ip_swap,number_ip]
  exact countQ_nn ..

theorem combined_square :
    ∃ m₀ : ℕ, ∀ L H : ℕ, ∀ [NeZero L] [NeZero H], m₀ ≤ L → m₀ ≤ H →
      ∀ K n : ℕ, n+1 < K → ∀ t : Twist, ∀ v : Full L H K, Below n v →
        1/25 * cost t v + 1/4 * twiceHit t v ≤ ‖combined L H K t v‖^2 := by
  obtain ⟨r,hr⟩ := square
  refine ⟨r,fun L H _ _ hl hh K n hn t v hv => ?_⟩
  have hk : n < K := by omega
  have h := number_sq (upper_proj t) hv hk
  have hu : countQ (upper L H t) v ≤ ‖number K (upper L H t) v‖^2 :=
    h.symm ▸ le_add_of_nonneg_right (sum_nonneg fun i _ => countQ_nn ..)
  have he := cross_nn t hv hk
  unfold ip at he
  rw [cost,combined_apply,norm_add_sq (𝕜:=ℂ)]
  change _ ≤ _ + 2 * (⟪fullOp t v,number K (upper L H t) v⟫_ℂ).re + _
  linarith only [he,hu,countQ_nn (upper L H t) v,hr L H hl hh K n hn t v hv]

end FCI.Bose.Canonical
