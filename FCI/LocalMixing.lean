module

public import FCI.LocalDifference

/-!
# Uniform convergence of genuinely local observables
-/

@[expose] public section
noncomputable section
open Real Filter Topology
namespace FCI.Box
open Cooling Fock Screen

theorem timeFactor_add (s t : ℝ) :
    timeFactor (s+t) = timeFactor s * timeFactor t := by
  rw [timeFactor,timeFactor,timeFactor,← exp_add]
  ring_nf

theorem timeFactor_lt : timeFactor 1 < 1 :=
  exp_lt_one_iff.mpr (by norm_num)

def mixCost (r D C : ℝ) := stepCost r D C / (1-timeFactor 1)

theorem mixCost_nn (r D : ℝ) {C : ℝ} (hc : 0 ≤ C) : 0 ≤ mixCost r D C :=
  div_nonneg (stepCost_nn r D hc) (sub_nonneg.mpr timeFactor_lt.le)

theorem telescope {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {x : E}
    {b t : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) (he : Tendsto f atTop (𝓝 x))
    (hd : ∀ t ≥ (0:ℝ), ‖f (t+1)-f t‖ ≤ b*timeFactor t) :
    ‖x-f t‖ ≤ b/(1-timeFactor 1)*timeFactor t := by
  have hp := sub_pos.mpr timeFactor_lt
  have h (n : ℕ) (s : ℝ) (hs : 0 ≤ s) :
      ‖f (s+n)-f s‖ ≤ b/(1-timeFactor 1)*timeFactor s := by
    induction n generalizing s with
    | zero =>
      rw [Nat.cast_zero,add_zero,sub_self,norm_zero]
      exact mul_nonneg (div_nonneg hb hp.le) (timeFactor_pos _).le
    | succ n ih =>
      rw [Nat.cast_succ,← add_assoc,add_right_comm]
      refine (norm_sub_le_norm_sub_add_norm_sub _ (f (s+1)) _).trans
        ((add_le_add (ih _ (by positivity)) (hd s hs)).trans_eq ?_)
      rw [timeFactor_add]
      field_simp
      ring
  have hg : Tendsto (fun n : ℕ => t+(n:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_left ht) tendsto_natCast_atTop_atTop
  exact le_of_tendsto ((he.comp hg).sub_const (f t)).norm (Eventually.of_forall fun n => h n t ht)

variable {L H : ℕ} [NeZero L] [NeZero H] {p : Pulse (Space L H)}
  {C r D t m : ℝ} {u : Cell L H} {X : EndC L H}

def LocalMixing (p : Pulse (Space L H)) (B : ℝ) :=
  ∀ u : Cell L H, ∀ m ≥ (1:ℝ), ∀ X : EndC L H, Supported (sites (inside u m)) 0 X →
    ∀ t ≥ (0:ℝ), ‖p.run t X - p.terminal X‖ ≤ B*m^2*‖X‖*timeFactor t

theorem MixingData.mix (h : MixingData p r D C) : LocalMixing p (mixCost r D C) := by
  intro u m hm X hx t ht
  have hb := mul_nonneg (mul_nonneg (stepCost_nn r D h.rate.nn) (sq_nonneg m)) (norm_nonneg X)
  rw [norm_sub_rev]
  refine (telescope hb ht (h.gap.op_tends X)
    (fun s hs => h.step hm hx hs (by linarith) le_rfl)).trans_eq ?_
  unfold mixCost
  ring

end FCI.Box
