module

public import FCI.Bose.Arc.Compensation

/-!
# A difference estimate for the compensated moving layer
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical.Arc
open Box Matrix Windows _root_.FCI.Frame
variable {a : Site} {m b : Bool} {R r C : ℝ}

theorem disk_step {s d : ℝ} {f : ℂ → ℂ}
    (h : Differentiable ℂ f) (hf : ∀ z : ℂ, ‖z‖ ≤ 2 → ‖f z‖ ≤ C)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (hd : d ∈ Set.Icc (0:ℝ) 1) :
    ‖f s - f d‖ ≤ C*|s-d| := by
  have hh (z) (hz : z ∈ Metric.closedBall (0:ℂ) 1) : ‖deriv f z‖ ≤ C :=
    unit_derivative h (r:=1) (by norm_num; exact hf) (by simpa using hz)
  have hm {b : ℝ} (hb : b ∈ Set.Icc (0:ℝ) 1) : (b:ℂ) ∈ Metric.closedBall (0:ℂ) 1 := by
    simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hb.1] using hb.2
  have he := (convex_closedBall (0:ℂ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => h z) hh (hm hd) (hm hs)
  rwa [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at he

theorem shifted_time {L H : ℕ} [NeZero L] [NeZero H] {p : Plan L H} {B s d : ℝ}
    (h : Safe a p B) (hs : s ∈ Set.Icc (0:ℝ) 1) (hd : d ∈ Set.Icc (0:ℝ) 1)
    (i j : Index L H)
    (hf : ∀ u : ℂ, ‖u‖ ≤ 2*‖pos a‖ → ‖Net.core p.t i j u‖ ≤ C) :
    ‖p.full a s i j - p.full a d i j‖ ≤ (1+2*overhead a) * ((1+B)*|s-d|) * C := by
  let f (z : ℂ) := Net.core p.t i j (z * pos a)
  have hh : Differentiable ℂ f :=
    (Net.core_diff _ _ _).comp (differentiable_id.mul_const _)
  have hc (z : ℂ) (hz : ‖z‖ ≤ 2) : ‖f z‖ ≤ C := hf _
    (by rw [norm_mul]; exact mul_le_mul_of_nonneg_right hz (norm_nonneg _))
  have he := disk_step hh hc hs hd
  have hb := hc d (by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hd.1]; linarith [hd.2])
  let g (x : ℝ) := Complex.exp (logRadial a p x i)
  have hg : ‖g s‖ ≤ 1 := by
    unfold g
    rw [Complex.norm_exp]
    exact exp_le_one_iff.mpr (h.radial_re _ _)
  have hl : ‖g s - g d‖ ≤ 2 * (overhead a * ((1+B)*|s-d|)) :=
    (half_drift (h.radial_re s i) (h.radial_re d i)).trans
      (mul_le_mul_of_nonneg_left (h.radial_lip hs hd i) (by norm_num))
  rw [full_entry _ _ hs.1,full_entry _ _ hd.1]
  change ‖g s * f s - g d * f d‖ ≤ _
  rw [show g s * f s - g d * f d = g s*(f s-f d)+(g s-g d)*f d by ring]
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul]
  have hn := (norm_nonneg _).trans hb
  have ho := (zero_le_one.trans (overhead_one a))
  have hp := h.nn
  have ht := (mul_le_of_le_one_left (norm_nonneg _) hg).trans he
  have hu := mul_le_mul hl hb (norm_nonneg _) (by positivity)
  linarith only [ht,hu,mul_nonneg (mul_nonneg hp (abs_nonneg (s-d))) hn]

namespace View

def dressed (k : Bool) (v : View a m R) := v.p.full a (v.time k)
def base (v : View a m R) := Bose.plane v.L v.H v.p.t

theorem plane_fast :
    Rapid false 1 (base : ArrayM (View a m R)) := by
  obtain ⟨r,h⟩ := some_decay
  obtain ⟨C,hc,hf⟩ := shift_fast h 0
  refine .of_plain (half_pos h.pos) hc fun v => ?_
  simpa only [shift_zero] using! (hf (L:=v.L) (H:=v.H) v.p.t 0 (by simp))

theorem dressed_track : Track false (dressed : Bool → ArrayM (View a m R)) := by
  obtain ⟨r,h⟩ := some_decay
  obtain ⟨D,hd,hg⟩ := shift_fast h ‖pos a‖
  obtain ⟨C,hc,hf⟩ := core_fast h (2*‖pos a‖)
  have ho := zero_le_one.trans (overhead_one a)
  constructor
  · intro k
    refine .of_plain (half_pos h.pos) hd fun v i j => ?_
    change ‖v.p.full a (v.time k) i j‖ ≤ _
    rw [Plan.full,phaseMat,diagonal_mul,norm_mul,v.safe.light,one_mul]
    apply hg
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (v.tick k).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (v.tick k).2
  · refine .of_fast speed_nn (half_pos h.pos) (show 0 ≤ (1+2*overhead a)*C by positivity)
      fun v i j => ?_
    rw [Pi.sub_apply,Matrix.sub_apply]
    have ht := shifted_time v.safe (v.tick true) (v.tick false) i j fun u hu =>
      hf v.p.t u hu i j
    refine ht.trans_eq ?_
    change _ = (1+2*overhead a)*C*((1+v.B)*|v.time true-v.time false|)*decay (r/2) i.1 j.1
    ring

end View

end FCI.Bose.Canonical.Arc
