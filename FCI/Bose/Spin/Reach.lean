module

public import FCI.Bose.Spin.Isolated

/-!
# One spin light cone covers the entire integration interval
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Box Fock Cooling Screen
open Box.Mesh (Clear readout CrossTest)
variable {L H N n : ℕ} [NeZero L] [NeZero H] {t s : Twist} {x : Cell L H}
    {A B : EndC L H} {r C μ m R ε δ : ℝ}
    {i j : Orb (Cell L H)} {u v w : Space L H}

open Flow Flow.Resolution

namespace Bounds
variable (p : Bounds)

def volume := volumeSum (p.r/2)
def velocity (μ : ℝ) := Radius.speed p.volume (base p.toRate μ) + 1
def reach (μ δ : ℝ) := 1 + 2*(5*p.r + 2*p.velocity μ*duration δ + p.volume)/p.r
def rate := min p.r (log 4)
def noise (m : ℝ) := exp (-p.rate*m)

theorem rate_pos : 0 < p.rate := lt_min p.pos (log_pos (by norm_num))
theorem volume_nn : 0 ≤ p.volume := volumeSum_pos _
theorem velocity_pos (μ : ℝ) : 0 < p.velocity μ :=
  Radius.velocity_pos _ (base_nn _ μ)

theorem reach_ge (μ : ℝ) (hd : 0 < δ) : 1 ≤ p.reach μ δ := by
  have := p.pos
  have := p.volume_nn
  have := p.velocity_pos μ
  have := duration_pos hd
  exact le_add_of_nonneg_right (by positivity)

theorem noise_pos (m : ℝ) : 0 < p.noise m := exp_pos _

theorem noise_leak (m : ℝ) : (4^⌈m⌉₊:ℝ)⁻¹ ≤ p.noise m := by
  rw [show (4:ℝ)^⌈m⌉₊ = exp ((⌈m⌉₊:ℝ)*log 4) by rw [exp_nat_mul,exp_log (by norm_num)],
    ← exp_neg,noise,neg_mul,exp_le_exp,neg_le_neg_iff,mul_comm p.rate]
  exact mul_le_mul (Nat.le_ceil m) (min_le_right ..) p.rate_pos.le (Nat.cast_nonneg _)

theorem noise_seam (hm : 0 ≤ m) : exp (-p.r*m) ≤ p.noise m :=
  exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left ..)) hm)

theorem ceil_le (hm : 1 ≤ m) : (⌈m⌉₊:ℝ) ≤ 2*m := by
  linarith only [Nat.ceil_lt_add_one (zero_le_one.trans hm),hm]

theorem budget_cone (μ : ℝ) (hd : 0 < δ) (hm : 1 ≤ m) :
    exp (4*p.r*m) * p.volume *
      exp (p.velocity μ*(⌈m⌉₊*duration δ) - p.r/2*(p.reach μ δ*m)) ≤ p.noise m := by
  have hv := p.volume_nn
  have hp := p.pos
  have hw : p.volume ≤ exp (p.volume*m) :=
    (le_mul_of_one_le_right hv hm).trans (le_trans (le_add_of_nonneg_right zero_le_one)
      (add_one_le_exp _))
  refine le_trans ?_ (p.noise_seam (zero_le_one.trans hm))
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (exp_pos _).le)
    (exp_pos _).le).trans ?_
  rw [← exp_add,← exp_add,exp_le_exp]
  have he : p.r/2*(p.reach μ δ*m) =
      (p.r/2 + 5*p.r + 2*p.velocity μ*duration δ + p.volume)*m := by
    unfold reach
    field_simp
    ring
  rw [he]
  have hi := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (ceil_le hm) (duration_pos hd).le) (p.velocity_pos μ).le
  linarith only [hi,mul_nonneg hp.le (zero_le_one.trans hm)]

end Bounds

end FCI.Bose.Spin
