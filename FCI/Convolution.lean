module

public import FCI.Wiener

/-!
# Regrouping by displacement and multiplying series
-/

@[expose] public section
noncomputable section
open Real
namespace FCI.Harmonic
open Box _root_.FCI.Frame

variable {r C B : ℝ} {f g : Twist → ℂ}

/-- A label may record an entire path. Only its total displacement
is retained in the final series. No independence of the phases is needed. -/
theorem group {ι : Type*} (d : ι → Site) (a : ι → ℂ)
    (hs : Summable fun i => weight r (d i) * ‖a i‖)
    (hb : ∑' i, weight r (d i) * ‖a i‖ ≤ C)
    (hv : ∀ t, HasSum (fun i => character (d i) t * a i) (f t)) : Budget r C f := by
  let b := fun z => ∑' i : (d ⁻¹' {z}), a i.val
  let u := fun z => ∑' i : (d ⁻¹' {z}), weight r (d i.val) * ‖a i.val‖
  have hu := hs.hasSum.tsum_fiberwise d
  have h : Summable fun i => ‖a i‖ :=
    (hv 0).summable.norm.congr fun i => by rw [norm_mul,unit,one_mul]
  have he (z : Site) : cost r b z ≤ u z := by
    have hl := norm_tsum_le_tsum_norm (f := fun i : d ⁻¹' {z} => a i.val)
      (h.subtype _)
    apply (mul_le_mul_of_nonneg_left hl (weight_pos r z).le).trans
    rw [← tsum_mul_left]
    exact le_of_eq (tsum_congr fun i => by rw [show d i.val = z from i.property])
  have hf : Summable (cost r b) := hu.summable.of_nonneg_of_le (cost_nn _ _) he
  refine ⟨b,⟨hf,fun t => ?_⟩,(hf.tsum_le_tsum he hu.summable).trans
    (hu.tsum_eq.le.trans hb)⟩
  have hval (z : Site) : character z t * b z =
      ∑' i : (d ⁻¹' {z}), character (d i.val) t * a i.val := by
    unfold b
    rw [← tsum_mul_left]
    exact tsum_congr fun i => by rw [show d i.val = z from i.property]
  exact (funext hval).symm ▸ (hv t).tsum_fiberwise d

theorem Budget.mul (hr : 0 ≤ r) (h : Budget r C f) (k : Budget r B g) :
    Budget r (C*B) (fun t => f t*g t) := by
  obtain ⟨a,ha,hu⟩ := h
  obtain ⟨b,hb,hv⟩ := k
  let d := fun z : Site × Site => z.1+z.2
  let c := fun z : Site × Site => a z.1 * b z.2
  have hg := ha.finite.mul_of_nonneg hb.finite (cost_nn _ _) (cost_nn _ _)
  have he (z : Site × Site) : weight r (d z) * ‖c z‖ ≤ cost r a z.1 * cost r b z.2 := by
    unfold d c cost
    rw [norm_mul,mul_mul_mul_comm]
    exact mul_le_mul_of_nonneg_right (weight_submul hr _ _) (by positivity)
  have hs := hg.of_nonneg_of_le (fun z => mul_nonneg (weight_pos _ _).le
    (norm_nonneg _)) he
  apply group d c hs
  · apply (hs.tsum_le_tsum he hg).trans
    rw [(ha.finite.hasSum.mul hb.finite.hasSum hg).tsum_eq]
    exact mul_le_mul hu hv (mass_nn _ _) ((mass_nn _ _).trans hu)
  · intro t
    have ht := (ha.value t).mul (hb.value t)
      (summable_norm_iff.mp ((ha.value t).summable.norm.mul_norm (hb.value t).summable.norm))
    have hl (z : Site × Site) : character (d z) t * c z =
        character z.1 t * a z.1 * (character z.2 t * b z.2) := by
      rw [show d z = z.1+z.2 from rfl,character_add]
      unfold c
      ring
    rw [funext hl]
    exact ht

theorem Local.add (h : Local r f) (k : Local r g) : Local r (fun t => f t+g t) := by
  obtain ⟨_,hf⟩ := h.budget
  obtain ⟨_,hg⟩ := k.budget
  exact (hf.add hg).locality

theorem Local.neg (h : Local r f) : Local r (fun t => -f t) := by
  obtain ⟨_,hf⟩ := h.budget
  exact hf.neg.locality

theorem Local.sub (h : Local r f) (k : Local r g) : Local r (fun t => f t-g t) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem Local.mul (hr : 0 ≤ r) (h : Local r f) (k : Local r g) :
    Local r (fun t => f t*g t) := by
  obtain ⟨_,hf⟩ := h.budget
  obtain ⟨_,hg⟩ := k.budget
  exact (hf.mul hr hg).locality

end FCI.Harmonic
