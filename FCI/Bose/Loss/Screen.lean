module

public import FCI.Bose.Loss.Collision
public import FCI.SmoothLoss

/-!
# Paying only a quadratic spatial variation by retaining uniform attenuation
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

def price (K : ℕ) (P : Envelope) := 2*P.M*K*(2*P.C)
def expense (K : ℕ) (P : Envelope) :=
  4*(price K P)^2 * volumeSum P.r + 2*price K P*(P.M^2*K)

theorem price_nn (K : ℕ) (P : Envelope) : 0 ≤ price K P := by
  have := P.Mpos
  have := P.Cpos
  unfold price
  positivity

theorem expense_nn (K : ℕ) (P : Envelope) : 0 ≤ expense K P := by
  have := price_nn K P
  have := volumeSum_pos P.r
  unfold expense
  positivity

theorem fading (hK : 1 ≤ K) (hf : ∀ y, f y ∈ Set.Icc (0:ℝ) 1)
    {a : SiteId L H → ℂ} (ha : Rooted (2*P.r) P.C x a)
    (double : Bool) (v : Full L H K) :
    ‖detect K (expand double (damp (transmit f) a)) v‖^2 ≤
      (1-f x^2)*‖detect K (expand double a) v‖^2 +
      expense K P * Screen.fee P.r f x * ‖v‖^2 := by
  have ht : 1-f x^2 ∈ Set.Icc (0:ℝ) 1 := transmit_ok hf (x,0)
  have hu := (damp_bound (transmit_ok hf) a).trans (P.rooted_sum ha)
  have hv := (damp_bound (f:=fun _ : SiteId L H => 1-f x^2) (fun _ => ht) a).trans (P.rooted_sum ha)
  unfold expense
  apply Fock.loss_price ht.1 (norm_nonneg _) (Screen.fee_nn ..) (price_nn K P) (norm_nonneg _)
    (detect_bound hK P.Mge hu double v) (slope_sq P.pos f x)
  refine (norm_le_norm_sub_add _ (detect K (expand double (damp (fun _ => 1-f x^2) a)) v)).trans ?_
  rw [add_comm]
  refine add_le_add (detect_const ht a double v) ((detect_diff hK P.Mge hu hv double v).trans ?_)
  simp only [damp_diff]
  rw [price,mul_assoc (2*P.M*K) (2*P.C) (2*f x*Screen.slope P.r f x + Screen.fee P.r f x)]
  have hm := P.Mpos
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (row_cost (P:=P) hf ha) (by positivity)) (norm_nonneg v)

end FCI.Bose.Loss
