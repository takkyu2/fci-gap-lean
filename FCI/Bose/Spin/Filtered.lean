module

public import FCI.Bose.Spin.UniformForm
public import FCI.DressedLocal

/-!
# Locality of the filtered spin perturbation and its primitive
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
variable {d : Scale L H r V} {Δ : ℝ} (b : Window Δ)
theorem Distributed.trade (h : Distributed d M K) (hm : 0 ≤ M)
    (hk : star K = K) (ha : Series d x N A) (hR : 1 ≤ R) (t : ℝ) :
    error (Supported.space (sites (d.region x R)) 0) (orbit K A t) ≤
      N*(V+1)*exp (-exponent b.κ r V M*√R)*exp (b.κ*√|t|) := by
  have hv := d.size
  have hn := ha.nn
  rcases time_or_space (V := V) b d.rate hm hR t with he|he
  · refine (h.orbit_error hm hk ha t R).trans (le_trans ?_ (le_mul_of_one_le_right
      (by positivity) (one_le_exp_iff.mpr (mul_nonneg b.pos.le (sqrt_nonneg _)))))
    exact mul_le_mul (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hn)
      (exp_le_exp.mpr he) (exp_pos _).le (by positivity)
  refine (error_norm _ _).trans ((orbit_norm hk A t).trans (ha.norm.trans ?_))
  rw [mul_assoc (N*(V+1)),← exp_add]
  exact (le_mul_of_one_le_right hn (le_add_of_nonneg_left hv)).trans
    (le_mul_of_one_le_right (by positivity) (one_le_exp_iff.mpr (by linarith only [he])))
end

section
variable {Δ : ℝ} {r' : ℝ} (b : Window Δ)
theorem approx_sqrt {ν : ℝ} (hν : 0 < ν) (h : ‖A‖ ≤ M)
    (he : ∀ z ≥ (1:ℝ), error (Supported.space (sites (inside x (z^2))) 0) A ≤ M*exp (-ν*z)) :
    SqrtTail x 0 ν 1 M A := by
  refine ⟨hν,le_rfl,h,fun z hz => ?_⟩
  obtain ⟨Y,hy,hi⟩ := nearest (Supported.space (sites (inside x (z^2))) 0) A
  refine ⟨Y,hy,hi.symm.le.trans ((he z hz).trans ?_)⟩
  exact mul_le_mul_of_nonneg_left (attenuation_mono hν.le
    (show z-1 ≤ z by linarith)) ((norm_nonneg _).trans h)

theorem filter_local (hr : 0 < r) (hm : 0 ≤ M)
    (h : Distributed (Scale.linear L H hr) M K) (hk : star K = K)
    (ha : Series (Scale.linear L H hr) x N A) :
    let V := volumeSum (r/2)
    let ν := exponent b.κ r V M
    SqrtTail x 0 ν 1 (N*Radius.gain b.mass V) (filtered b K A) ∧
    SqrtTail x 0 ν 1 (N*Radius.gain b.mass V) (Flow.transport b K A) := by
  let V := volumeSum (r/2)
  let ν := exponent b.κ r V M
  have hn := ha.nn
  have hv : 0 ≤ V := volumeSum_pos _
  have hp := exponent_pos b hr V hm
  have he (z : ℝ) (hz : 1 ≤ z) :
      error (Supported.space (sites (inside x (z^2))) 0) (filtered b K A) ≤
          N*Radius.gain b.mass V*exp (-ν*z) ∧
      error (Supported.space (sites (inside x (z^2))) 0) (Flow.transport b K A) ≤
          N*Radius.gain b.mass V*exp (-ν*z) := by
    have hi := h.trade b hm hk ha (R := z^2) (one_le_pow₀ hz)
    rw [sqrt_sq (zero_le_one.trans hz)] at hi
    have hj := filter_pair b hk (by positivity) hi
    rw [show N*Radius.gain b.mass V*exp (-ν*z) = N*(V+1)*exp (-ν*z)*b.mass by unfold Radius.gain; ring]
    exact hj
  exact ⟨approx_sqrt hp ((orbit_mass b hk A).trans
    (mul_le_mul ha.norm (gain_ge b hv) b.mass_nn hn)) (fun z hz => (he z hz).1),
    approx_sqrt hp ((primitive_mass b hk A).trans
    (mul_le_mul ha.norm (gain_ge b hv) b.mass_nn hn)) (fun z hz => (he z hz).2)⟩
end

section
variable {ν : ℝ}
theorem root_approx (hv : 0 < ν) (ha : SqrtTail x 0 ν 1 M A) (n : ℕ)
    (hb : Supported (sites (inside x (((n:ℝ)+1)^2))) 0 B)
    (he : ‖A-B‖ ≤ M*exp (-ν*n)) :
    Series (Scale.rooted L H (show 0 < ν/8 by positivity)) x (runningCost M ν (n+1)) B := by
  let d := Scale.rooted L H (show 0 < ν/8 by positivity)
  have step (n : ℕ) {Z : EndC L H}
      (hz : Supported (sites (inside x (((n:ℝ)+1)^2))) 0 Z)
      (hu : ‖Z‖ ≤ 2*M*exp (-ν*(n-1:ℝ))) :
      Series d x (2*M*exp (-(ν/2)*n+2*ν)) Z := by
    have hi : Supported (sites (d.region x (n+1))) 0 Z := by
      rw [show d.region x (n+1) = inside x (((n:ℝ)+1)^2) from root_region _ (by positivity)]
      exact hz
    refine (Series.atom (d := d) (R := n+1) (by positivity) hi).mono
      ((mul_le_mul_of_nonneg_right hu (exp_pos _).le).trans ?_)
    rw [mul_assoc,← exp_add]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) ha.nn)
    rw [exp_le_exp]
    linarith only [hv]
  induction n generalizing B with
  | zero =>
    rw [← cost_step hv,show runningCost M ν 0 = 0 by simp [runningCost],zero_add]
    apply step 0 hb
    rw [Nat.cast_zero,mul_zero,exp_zero,mul_one] at he
    rw [Nat.cast_zero,zero_sub,neg_mul_neg,mul_one]
    refine le_trans ?_ (le_mul_of_one_le_right
      (mul_nonneg (by norm_num) ha.nn) (one_le_exp_iff.mpr hv.le))
    have hi := norm_le_norm_sub_add B A
    rw [norm_sub_rev] at hi
    linarith only [he,hi,ha.norm]
  | succ n ih =>
    obtain ⟨Y,hy,hy'⟩ := ha.approx ((n:ℝ)+1) (by simp)
    rw [add_sub_cancel_right,attenuation] at hy'
    have hh := ih hy hy'
    have hi := (d.monotone (x := x)
      (show (n:ℝ)+1 ≤ ((n+1:ℕ):ℝ)+1 by simp))
    rw [show d.region x _ = _ from root_region (R := (n:ℝ)+1) _ (by positivity),
      show d.region x _ = _ from root_region (R := ((n+1:ℕ):ℝ)+1) _ (by positivity)] at hi
    have hc := step (n+1) (hb.sub (hy.mono (sites_mono hi))) (by
      have hu := norm_sub_le_norm_sub_add_norm_sub B A Y
      rw [norm_sub_rev B A] at hu
      have hn := he.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left (show (n:ℝ) ≤ ((n+1:ℕ):ℝ) by simp)
          (neg_nonpos.mpr hv.le))) ha.nn)
      rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
      linarith only [hu,hn,hy'])
    rw [← cost_step hv]
    simpa only [add_sub_cancel] using hh.plus hc

theorem root_series (hv : 0 < ν) (ha : SqrtTail x 0 ν 1 M A) :
    Series (Scale.rooted L H (show 0 < ν/8 by positivity)) x (M*packing ν) A := by
  obtain ⟨n,hn⟩ := exists_nat_gt (√(2*(L+(H:ℝ))))
  have hi : 2*(L+(H:ℝ)) ≤ ((n:ℝ)+1)^2 := by
    exact (sqrt_le_iff.mp (hn.le.trans (le_add_of_nonneg_right zero_le_one))).2
  refine (root_approx hv ha n (B := A) (by rw [sites_cover x hi]; exact ha.global)
    (by rw [sub_self,norm_zero]; exact mul_nonneg ha.nn (exp_pos _).le)).mono ?_
  exact mul_le_of_le_one_right (mul_nonneg ha.nn (packing_pos hv).le)
    (sub_le_self _ (exp_pos _).le)
end

end FCI.Bose.Spin
