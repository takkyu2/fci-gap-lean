module

public import FCI.Bose.Canonical.NetDrift

/-!
# Fixing the radius and then the chemical potential before the box or the twist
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

def allowance := stake * weight / 36 / 40000000
def volumeLoss (k : ℕ) := 98 * (2*Screen.shell 1 k)^2

theorem allowance_pos : 0 < allowance := by
  have := stake_pos
  have := weight_pos
  unfold allowance; positivity

structure Affordable (P : Envelope) (k : ℕ) (s : ℝ) : Prop where
  pos : 0 < k
  small : s ∈ Set.Ioo (0:ℝ) (1/1000)
  charge : volumeLoss k * (s*2) ≤ allowance
  energy : 2 * expense P * (1176 * Screen.moment P.r / k) ≤ allowance

theorem choose_radius (P : Envelope) : ∃ k s, Affordable P k s := by
  have ha := allowance_pos
  obtain ⟨m,hm⟩ := exists_nat_gt (2 * expense P * (1176 * Screen.moment P.r) / allowance)
  let k := m+1
  have hk : 0 < k := Nat.succ_pos _
  have hd : 2*expense P*(1176*Screen.moment P.r / k) ≤ allowance := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < (k:ℝ)),mul_comm allowance]
    exact ((div_lt_iff₀ ha).mp hm).le.trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ _)) ha.le)
  have hv : 0 ≤ volumeLoss k := by unfold volumeLoss; positivity
  let s := min (1/2000:ℝ) (allowance / (2*volumeLoss k+1))
  have hs : 0 < s := by unfold s; positivity
  have ht : s * (2*volumeLoss k+1) ≤ allowance :=
    (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  exact ⟨k,s,hk,⟨hs,lt_of_le_of_lt (min_le_left ..) (by norm_num)⟩,by linarith,hd⟩

variable [NeZero L] [NeZero H] {k : ℕ}

theorem sites_base (u : Cell L H) (hk : 0 < k) :
    ∑ i : SiteId L H, (base u 1 k i.1)^2 ≤ volumeLoss k := by
  refine le_trans ?_ (base_loss u (show (1:ℝ) ≤ 1 from le_rfl) k)
  refine sum_le_sum fun i _ => ?_
  have ht := transmit_ok (fun y => base_ok u y 1 hk) i
  have he := mul_le_mul_of_nonneg_left ht.2 ht.1
  rw [sq (transmit _ _)]
  unfold transmit at *
  linarith only [he]

theorem Affordable.low (ha : Affordable P k s) (h : Least θ hp n s a v)
    (hk : n+2 < K) (hr : Repeats L H p) (hu : Sampled L H θ) (hg : RootSamples L H θ P)
    (i : SiteId L H) (hz : ‖z‖ ≤ Frame.span 1 1)
    (hd : Ceiling θ v (mass θ v (Bose.tile i+z))) :
    mass θ v (Bose.tile i+z) ≤ ‖v‖^2/10000000 := by
  let f := base i.1 1 k
  let D := mass θ v (Bose.tile i+z)
  let Y := ‖v‖^2+D
  have hs : s ∈ Set.Ico (0:ℝ) 1 :=
    ⟨ha.small.1.le,lt_trans ha.small.2 (by norm_num)⟩
  have hy : 0 ≤ Y := add_nonneg (sq_nonneg _) hd.nn
  have hf (x) : f x ∈ Set.Icc (0:ℝ) 1 := base_ok _ _ _ ha.pos
  have he : f i.1 = 1 := base_full zero_lt_one ha.pos (by simp)
  have hl := hd.flux_ge hu h.below hk (h.vacant hk hs.2) hp hr hf hg i hz he
  have ht := (h.flux_le hk hs hd hu f).trans
    (mul_le_mul_of_nonneg_right (sites_base i.1 ha.pos)
      (show 0 ≤ s * (2 * Y) by have := hs.1; positivity))
  have hc : fluxCost θ p v f ≤ allowance * Y := by
    rw [← mul_assoc,← mul_assoc] at ht
    linarith only [ht,mul_le_mul_of_nonneg_right ha.charge hy]
  have hu' := (mul_le_mul_of_nonneg_left (base_cost i.1 P.pos (show (1:ℝ) ≤ 1 from le_rfl)
    ha.pos) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (expense_nn P))).trans ha.energy
  have hx : stake * weight / 36 * D ≤ allowance * Y + allowance * Y :=
    hl.trans (add_le_add hc (mul_le_mul_of_nonneg_right hu' hy))
  have hv : 0 < stake * weight / 36 := by have := stake_pos; have := weight_pos; positivity
  apply le_of_mul_le_mul_left _ hv
  unfold Y D allowance at hx
  linarith only [hx,mul_nonneg hv.le hd.nn]

end FCI.Bose.Canonical
