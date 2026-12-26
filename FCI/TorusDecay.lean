module

public import FCI.TorusDist

/-!
# Summable exponential kernels uniformly on all finite tori
-/

@[expose] public section
noncomputable section
open Real Finset
namespace FCI.Box
open _root_.FCI.Frame

def volumeSum (r : ℝ) := ∑' z : Site, exp (-r * ‖Z z‖)

theorem volumeSum_pos (r : ℝ) : 0 ≤ volumeSum r := tsum_nonneg fun _ => (exp_pos _).le

theorem volumeSum_finite {r : ℝ} (hr : 0 < r) :
    Summable fun z : Site => exp (-r * ‖Z z‖) := by
  let d := exp (-r/2)
  let t := fun i : ℤ => d^i.natAbs
  have hd : 0 < d := exp_pos _
  have h : HasSum (fun i : ℕ => t i) (1-d)⁻¹ := by
    simpa [t] using hasSum_geometric_of_lt_one hd.le
      (show d < 1 from exp_lt_one_iff.mpr (by linarith))
  have h' : HasSum (fun i : ℕ => t (-↑i)) (1-d)⁻¹ := by simpa [t] using h
  have s := (HasSum.of_nat_of_neg (f := t) h h').summable
  have ht : 0 ≤ t := fun _ => pow_nonneg hd.le _
  apply (s.mul_of_nonneg s ht ht).of_nonneg_of_le (fun z => (exp_pos _).le)
  intro z
  change exp (-r * ‖Z z‖) ≤ d^z.1.natAbs * d^z.2.natAbs
  rw [← pow_add,← show Harmonic.radius z = z.1.natAbs+z.2.natAbs from rfl,
    show d = exp (-r/2) from rfl,← Real.exp_nat_mul,exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left (radius_norm z) hr.le]

variable {L H : ℕ} [NeZero L] [NeZero H] {r : ℝ}

def decay (r : ℝ) (x y : Cell L H) := exp (-r * sep x y)

theorem decay_pos (r : ℝ) (x y : Cell L H) : 0 < decay r x y := exp_pos _

theorem decay_le (hr : 0 ≤ r) (x y : Cell L H) : decay r x y ≤ 1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) (sep_nn _ _))

theorem decay_sum (hr : 0 < r) (x : Cell L H) :
    ∑ y, decay r x y ≤ volumeSum r := by
  let f := fun y => short (y-x)
  have hi : Function.Injective f := fun _ _ h => sub_left_inj.mp (short_inj h)
  have ht := (volumeSum_finite hr).sum_le_tsum (univ.image f) (fun _ _ => (exp_pos _).le)
  rw [sum_image hi.injOn] at ht
  exact ht

theorem decay_back (hr : 0 < r) (y : Cell L H) :
    ∑ x, decay r x y ≤ volumeSum r := by
  simp_rw [decay,sep_symm _ y]
  exact decay_sum hr y

theorem decay_mono {s : ℝ} (h : s ≤ r) (x y : Cell L H) :
    decay r x y ≤ decay s x y :=
  exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (sep_nn _ _))

theorem decay_comp (hr : 0 ≤ r) (x y z : Cell L H) :
    decay r x y * decay r y z ≤ decay r x z := by
  rw [decay,decay,decay,← exp_add,← mul_add,exp_le_exp]
  exact mul_le_mul_of_nonpos_left (sep_tri _ _ _) (neg_nonpos.mpr hr)

end FCI.Box
