module

public import FCI.Bose.Loss.Decay
public import FCI.PulseLimit

/-!
# Spectral bound and convergence of the capped cooling semigroup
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
open Cooling
namespace Buffer
variable (b : Buffer p ε)

theorem square (hl : p.minimum ≤ L) (hh : p.minimum ≤ H) (t : Twist) (u : p.space L H) :
    1/100*val (b.bath L H t).rate u ≤ ‖(b.bath L H t).rate u‖^2 := by
  rw [b.rate_val,b.rate_apply]
  refine le_trans (le_add_of_nonneg_right ?_) (p.local_square hl hh t u)
  refine sum_nonneg fun _ _ => sum_nonneg fun _ _ => ?_
  unfold remote; split <;> positivity

theorem gapped (hl : p.minimum ≤ L) (hh : p.minimum ≤ H) (he : ε < 1/100) (t : Twist) :
    Pulse.Gapped (b.bath L H t) (1/100) (1/100-ε) := by
  let q := b.bath L H t
  refine ⟨by norm_num, sub_pos.mpr he,fun v => ?_,fun s hs v => ?_⟩
  · let W := LinearMap.ker q.rate.toLinearMap
    obtain ⟨w,hw,hd⟩ := square_distance (A:=q.rate.toLinearMap)
      q.rate_symm q.rate_nn (b.square hl hh t) v
    have hw' : w ∈ W := LinearMap.mem_ker.mpr hw
    have hv := W.sub_starProjection_mem_orthogonal v
    have ho : ⟪W.starProjection v-w,v-W.starProjection v⟫_ℂ = 0 :=
      hv _ (W.sub_mem (W.starProjection_apply_mem v) hw')
    have ht : ‖v-w‖^2 = ‖W.starProjection v-w‖^2 + ‖v-W.starProjection v‖^2 := by
      rw [sq,sq,sq,← norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho,
        show W.starProjection v-w+(v-W.starProjection v) = v-w by abel]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 1/100)) hd
    rw [ht]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · rw [b.rate_val]
    exact b.decay hl hh t hs v

end Buffer

end FCI.Bose.Loss
