module

public import FCI.Bose.Canonical.SiteDrift
public import FCI.SmoothLoss

/-!
# Dirichlet error in the local contact drift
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
open JetSeries Radial
variable {w : Full L H K} {p : ℂ → ℝ} {s a b : ℝ} {N : ℕ}
open Screen
variable {hp : Mild p} {D : ℝ} {P : Envelope} {f : Cell L H → ℝ} {c : Cell L H}

def expense (P : Envelope) := 144*P.C^2*volumeSum P.r + 12*P.C

theorem expense_nn (P : Envelope) : 0 ≤ expense P := by
  have := P.Cpos
  have := volumeSum_pos P.r
  unfold expense; positivity

theorem pay_gradient {r u z g l : ℝ} (hc : 0 ≤ P.C) (hr : 0 ≤ r) (hu : u ≤ r) (hg : 0 ≤ g)
    (hl : l^2 ≤ volumeSum P.r * g) :
    6*r*u * (2*P.C * (2*z*l+g)) ≤ z^2*u^2 + expense P * g*r^2 := by
  have h := mul_le_mul_of_nonneg_left hl (show 0 ≤ 144*P.C^2*r^2 by positivity)
  have h' := mul_le_mul_of_nonneg_left hu (show 0 ≤ 12 * P.C * g * r by positivity)
  unfold expense
  linarith only [h,h',sq_nonneg (z*u-12*P.C*r*l)]

def dissipation (t : Twist) (v : Full L H K) (f : Cell L H → ℝ) (y : ℂ) :=
  ∑ i : SiteId L H, (f i.1)^2 * component t v i y

theorem dissipation_cont (t : Twist) (v : Full L H K) (f : Cell L H → ℝ) :
    Continuous (dissipation t v f) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (drift_cont t v (unitRow i))

variable [NeZero L] [NeZero H]

theorem Ceiling.gradient (hd : Ceiling θ v D) (hs : Sampled L H θ)
    (hv : Below n v) (hk : n < K) (hq : Vacant θ v)
    (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) (hg : Rooted (2*P.r) P.C c (probe L H θ y)) :
    (f c)^2 * mass θ v y ≤ dissipation θ v f y + expense P * fee P.r f c * (‖v‖^2+D) := by
  let r := √(‖v‖^2+D)
  let u := ‖removed θ v y‖
  have h0 : 0 ≤ ‖v‖^2+D := add_nonneg (sq_nonneg _) hd.nn
  have hr : 0 ≤ r := sqrt_nonneg _
  have hr' : r^2 = ‖v‖^2+D := sq_sqrt h0
  have hu : u ≤ r := le_of_sq_le_sq (hr'.symm ▸
    (hd.bound y).trans (le_add_of_nonneg_left (sq_nonneg _))) hr
  have ht : (f c)^2 * (2*mass θ v y) - dissipation θ v f y ≤
      6*r*u * (2*P.C * (2*f c*Screen.slope P.r f c + fee P.r f c)) := by
    rw [← sum_component θ hv hk,dissipation,mul_sum,← sum_sub_distrib]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (row_cost (P:=P) hf hg)
      (show 0 ≤ 6*r*u by unfold u; positivity))
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [← sub_mul,show f c ^ 2 - f i.1 ^ 2 = transmit f i - (1-f c^2) by unfold transmit; ring]
    refine (le_abs_self _).trans ?_
    rw [abs_mul,mul_left_comm (6*r*u)]
    exact mul_le_mul_of_nonneg_left (hd.component_bound hs hv hk hq i y) (abs_nonneg _)
  have h := ht.trans (pay_gradient (P:=P) P.Cpos.le hr hu (fee_nn ..) (slope_sq P.pos f c))
  rw [hr',show u^2 = mass θ v y from rfl] at h
  linarith only [h]

end FCI.Bose.Canonical
