module

public import FCI.Bose.Relax.Scale

/-!
# The reweighted pulse has the same generator even at zero-mass nodes
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Relax
open Canonical Cap Loss Box Cooling
variable {L H : ℕ} [NeZero L] [NeZero H] {t : Twist}

theorem gain_eq (L H : ℕ) [NeZero L] [NeZero H] (t : Twist) :
    (flow L H t).gain = (Filt.bath L H t).gain := by
  apply ContinuousLinearMap.ext
  intro A
  apply ContinuousLinearMap.ext
  intro w
  apply ext_inner_left ℂ
  intro v
  rw [Pulse.gain_inner,Pulse.gain_inner]
  change (∑ z : Filt.Idx L H t, (GridWeight (design.net L H t) z.1:ℂ) *
    ⟪raw z v,A (raw z w)⟫_ℂ) =
    ∑ z : Filt.Idx L H t, ((1:ℝ):ℂ) * ⟪Filt.composed z v,A (Filt.composed z w)⟫_ℂ
  refine sum_congr rfl fun z _ => ?_
  rw [Complex.ofReal_one,one_mul,factor_raw,factor_raw,map_smul,inner_smul_left,inner_smul_right,
    ← mul_assoc,Complex.conj_mul',←Complex.ofReal_pow,factor_sq]

theorem rate_eq (L H : ℕ) [NeZero L] [NeZero H] (t : Twist) :
    (flow L H t).rate = (Filt.bath L H t).rate := by rw [Pulse.rate,gain_eq]; rfl

theorem gen_eq (L H : ℕ) [NeZero L] [NeZero H] (t : Twist) :
    (flow L H t).gen = (Filt.bath L H t).gen := by rw [Pulse.gen,gain_eq,rate_eq]; rfl

theorem run_eq (L H : ℕ) [NeZero L] [NeZero H] (t : Twist) (s : ℝ) :
    (flow L H t).run s = (Filt.bath L H t).run s := by rw [Pulse.run,gen_eq]; rfl

theorem limit_eq (A : Action L H) (v : Chamber L H) :
    (flow L H t).limit A v = (Filt.bath L H t).limit A v := by
  simp only [Pulse.limit,run_eq]

theorem gapped (hl : design.minimum ≤ L) (hh : design.minimum ≤ H) (t : Twist) :
    Pulse.Gapped (flow L H t) (1/100) (1/200) := by
  have hg := cooling_gap hl hh t
  refine ⟨hg.pos,hg.speed,?_,?_⟩
  · rw [rate_eq]; exact hg.gap
  intro s hs v
  rw [run_eq,rate_eq]
  exact hg.decay s hs v

end FCI.Bose.Relax
