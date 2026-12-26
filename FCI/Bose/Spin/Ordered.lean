module

public import FCI.Bose.Spin.Filtered

/-!
# The ordered quasi-local spin path
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Cooling Box Screen Fock Flow Flow.Resolution MeasureTheory Metric Radius Filtering
variable {L H : ℕ} [NeZero L] [NeZero H] {r V M N R D : ℝ} {x y c : Cell L H}
  {A B K : EndC L H} {S T : Finset (Cell L H)}

section
omit [NeZero L] [NeZero H]
variable {d : Scale L H r V} {G : ℝ → EndC L H} {C s t : ℝ}
theorem pull_error (h : Driven G C) (hm : 0 ≤ M) (ht : 0 ≤ t)
    (hg : ∀ s ∈ Set.Icc 0 t, Distributed d M (G s)) (ha : Series d x N A) (R : ℝ) :
    error (Supported.space (sites (d.region x R)) 0) (Flow.pull (ordered G t) A) ≤
      N*V*exp ((Radius.speed V M+1)*t-(r/2)*R) := by
  let B := Flow.pull (ordered G t) A
  have hh : DrivenOn d M t (fun s => -(G (t-s))) (fun s => push G B (t-s)) := by
    refine ⟨ht,hm,back_path h B t,fun s _ => ?_,fun s hs => ?_⟩
    · rw [star_neg (G _),h.skew]
    exact (hg (t-s) ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩).neg
  have he : push G B (t-0) = A := by
    rw [sub_zero,push]
    simpa only [B,Flow.pull_apply,star_star] using pull_conjugate (h.unit t) A
  have hi := hh.region (c := x) (N := N) (by rw [he]; exact ha) R
  simpa only [sub_self,push,h.init,star_one,one_mul,mul_one] using! hi
end

section
variable {G : ℝ → EndC L H} {C t : ℝ}

theorem pull_local {ν : ℝ} (hv : 0 < ν) (h : Driven G C) (hm : 0 ≤ M)
    (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hg : ∀ s ∈ Set.Icc 0 t, Distributed
      (Scale.rooted L H (show 0 < ν/8 by positivity)) M (G s))
    (ha : SqrtTail x 0 ν 1 N A) :
    SqrtTail x 0 (ν/8/2) 1 (N*movingGain ν M (rootVolume (ν/8/2) 0))
      (Flow.pull (ordered G t) A) := by
  let V := rootVolume (ν/8/2) 0
  have hs := root_series hv ha
  have hn := ha.nn
  have hp := packing_pos hv
  have hV : 0 ≤ V := rootVolume_nn ..
  refine approx_sqrt (by positivity) ((pull_norm (h.unit t) A).trans
    (hs.norm.trans (mul_le_mul_of_nonneg_left (movingGain_one hv hm hV) hn))) ?_
  intro z hz
  have he := pull_error h hm ht.1 hg hs z
  rw [root_region _ (zero_le_one.trans hz)] at he
  refine he.trans ?_
  have hb : exp ((Radius.speed V M+1)*t-(ν/8/2)*z) ≤ exp (Radius.speed V M+1)*exp (-(ν/8/2)*z) := by
    rw [← exp_add,neg_mul,← sub_eq_add_neg,exp_le_exp]
    exact sub_le_sub (mul_le_of_le_one_right (velocity_pos V hm).le ht.2) le_rfl
  change N*packing ν*V*_ ≤ N*movingGain ν M V*_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
    (by positivity : 0 ≤ N*packing ν)) hb (exp_pos _).le (by positivity)).trans_eq ?_
  unfold movingGain
  ring
end

section
structure Path (hr : 0 < r) (M N : ℝ) (K W : EndC L H) : Prop where
  base : Distributed (Scale.linear L H hr) M K
  change : Distributed (Scale.linear L H hr) N W
  hk : star K = K
  hw : star W = W
  bound : 0 ≤ M
  size : 0 ≤ N
  small : N ≤ 1
end

section
variable {Δ : ℝ} (b : Window Δ) {W : EndC L H} {s : ℝ}
namespace Path

variable {hr : 0 < r} (h : Path hr M N K W)
include h

theorem ramp_budget (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Distributed (Scale.linear L H hr) (M+1) (ramp K W s) := by
  rw [Flow.ramp,← Complex.coe_smul]
  refine h.base.add ((h.change.mul _).mono ?_)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs.1]
  exact (mul_le_of_le_one_left h.size hs.2).trans h.small

theorem filtered_local (hs : s ∈ Set.Icc (0:ℝ) 1)
    (ha : Series (Scale.linear L H hr) x N A) :
    SqrtTail x 0 (rate b.κ r M) 1 (N*Radius.factor b r) (filtered b (ramp K W s) A) ∧
    SqrtTail x 0 (rate b.κ r M) 1 (N*Radius.factor b r) (Flow.transport b (ramp K W s) A) :=
  filter_local b hr (add_nonneg h.bound zero_le_one) (h.ramp_budget hs)
    (ramp_self h.hk h.hw s) ha

theorem skew_local (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Distributed (Scale.rooted L H (show 0 < rate b.κ r M/8 from
      div_pos (rate_pos b hr h.bound) (by norm_num)))
      (Radius.factor b r * packing (rate b.κ r M)) (drive b K W s) := by
  obtain ⟨F,hf,he⟩ := h.change
  have hv := rate_pos b hr h.bound
  refine ⟨fun x => Flow.transport b (ramp K W s) (F x),fun x => ?_,?_⟩
  · exact (root_series hv (h.filtered_local b hs (hf x)).2).mono
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (factor_nn b r) h.small)
        (packing_pos hv).le)
  rw [← transport_sum b (ramp_self h.hk h.hw s),he]
  rfl

end Path
end

end FCI.Bose.Spin
