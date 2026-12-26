module

public import FCI.Bose.Arc.Filtered

/-!
# Remote generator estimate for an observable deep in a patch
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical.Arc
open Cooling Box Screen Fock Flow Flow.Resolution MeasureTheory Metric Radius
variable {L H : ℕ} {r V M N R D δ : ℝ} {x y c : Cell L H}
  {A B K : EndD L H} {S T : Finset (Cell L H)} {d : Scale L H r V} {t : ℝ}
open _root_.FCI.Frame
variable {Δ : ℝ} (w : Filtering.Window Δ)
variable [NeZero L] [NeZero H] {b ν : ℝ}

theorem near_decay (hr : 0 < r) (hn : ν ≤ r/4) (hb : 4 ≤ b)
    (he : rootDist c x ≤ b/2) :
    inFactor (5*r) c (b^2) x ≤ attenuation (ν/8) b * attenuation (ν/8) (rootDist c x) := by
  rw [inFactor,← attenuation_add,attenuation,exp_le_exp]
  have hh : b ≤ max (b^2 - sep c x) 0 := by
    apply le_trans _ (le_max_left ..)
    rw [← rootDist_sq]
    nlinarith [rootDist_nn c x]
  have hw := rootDist_nn c x
  linarith only [mul_le_mul_of_nonneg_left hh hr.le,mul_le_mul_of_nonneg_left he hr.le,
    mul_le_mul_of_nonneg_right hn (show 0 ≤ b+rootDist c x by linarith),
    mul_nonneg hr.le (show 0 ≤ b by linarith)]

theorem far_decay (hn : 0 < ν) (he : b/2 ≤ rootDist c x) :
    exp (-ν*(rootDist c x/2)) ≤ attenuation (ν/8) b * attenuation (ν/8) (rootDist c x) := by
  rw [← attenuation_add,attenuation,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left he hn.le,mul_nonneg hn.le (rootDist_nn c x)]

theorem remote_regions (hb : 4 ≤ b) (he : b/2 ≤ rootDist c x) :
    Disjoint (inside c ((b/4)^2)) (inside x ((rootDist c x/2)^2)) := by
  rw [disjoint_left]
  intro y hy hx
  have ht := sep_tri c y x
  rw [sep_symm y x,← rootDist_sq c x] at ht
  nlinarith [(mem_filter.mp hy).2,(mem_filter.mp hx).2]

theorem drive_term (hr : 0 < r)
    (h : Distributed (fast L H hr) M K) (hm : 0 ≤ M) (hk : star K = K)
    (hn : 0 ≤ N) (hb : 4 ≤ b)
    (hf : Series (fast L H hr) x (N * inFactor (5*r) c (b^2) x) B)
    (ha : Spin.Supported (towers (inside c ((b/4)^2))) 0 A) :
    let ν := exponent w.κ r (volumeSum (r/2)) M
    ‖adjointAction A (Flow.transport w K B)‖ ≤
      2*‖A‖*(N*(volumeSum (r/2)+1)*w.mass) *
        (attenuation (ν/8) b * attenuation (ν/8) (rootDist c x)) := by
  intro ν
  have hν : 0 < ν := exponent_pos w hr _ hm
  have hv := volumeSum_pos (r/2)
  have hw := w.mass_nn
  rw [mul_assoc (2*‖A‖)]
  by_cases e : rootDist c x ≤ b/2
  · have hl := near_decay hr (show ν ≤ r/4 from min_le_left ..) hb e
    have h₁ := (adjointAction A).le_opNorm (Flow.transport w K B)
    refine h₁.trans (mul_le_mul (action_norm A) ?_ (norm_nonneg _) (by positivity))
    refine (primitive_mass w hk B).trans ?_
    have hu := (hf.norm.trans (mul_le_mul_of_nonneg_left hl hn)).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hn
        (le_add_of_nonneg_left hv)) (mul_nonneg (attenuation_pos ..).le (attenuation_pos ..).le))
    exact (mul_le_mul_of_nonneg_right hu hw).trans_eq (by ring)
  have h₁ : b/2 ≤ rootDist c x := (not_le.mp e).le
  have h₂ : 1 ≤ rootDist c x/2 := by linarith
  have hh := h.remote w hm hk hf (one_le_pow₀ (n:=2) h₂)
  rw [Real.sqrt_sq (zero_le_one.trans h₂)] at hh
  refine (fixed_action ha (remote_regions hb h₁) _).trans
    (mul_le_mul_of_nonneg_left (hh.trans ?_) (by positivity))
  have hx : inFactor (5*r) c (b^2) x ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_max_right ..))
  have ht := mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right hn hx) (by positivity : 0 ≤ volumeSum (r/2)+1)) (far_decay hν h₁)
    (exp_pos _).le (by positivity)
  exact (mul_le_mul_of_nonneg_right ht hw).trans_eq (by ring)

end FCI.Bose.Canonical.Arc
