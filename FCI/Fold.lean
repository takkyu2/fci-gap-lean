module

public import FCI.Domains

/-!
# Periodizing an integrable kernel on a sheared box
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace FCI.Box
open _root_.FCI.Frame

variable (L H : ℕ) [NeZero L] [NeZero H]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
theorem unfold_enorm {f : ℂ → E} (hf : Integrable f) :
    ∑' j, ∫⁻ z in tile L H 0, ‖f (z+periods L H j)‖ₑ ≠ ∞ := by
  let e : Site ≃ (periods L H).range := Equiv.ofInjective (periods L H) (periods_injective L H)
  have h : ∫⁻ z, ‖f z‖ₑ ≠ ∞ := hf.hasFiniteIntegral.ne
  rw [(rect_domain L H).lintegral_eq_tsum'' _,← e.tsum_eq] at h
  convert h using 1
  apply tsum_congr
  intro j
  rw [Measure.restrict_congr_set (rect_ae L H 0)]
  change _ = ∫⁻ z in tile L H 0, ‖f (periods L H j + z)‖ₑ
  simp only [add_comm (periods L H j)]

theorem fold_plane {f g : ℂ → E} (hf : Integrable f)
    (hs : ∀ z, HasSum (fun j => f (z+periods L H j)) (g z)) :
    ∫ z in tile L H 0, g z = ∫ z, f z := by
  rw [tile_unfold L H hf,← integral_tsum (f := fun j z => f (z+periods L H j))
    (fun j => (hf.comp_add_right _).aestronglyMeasurable.restrict) (unfold_enorm L H hf)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => (hs z).tsum_eq.symm)

theorem periodic_bound {f : ℂ → ℝ} (hf : Continuous f)
    (hp : ∀ z j, f (z+periods L H j) = f z) : ∃ M : ℝ, 0 ≤ M ∧ ∀ z, f z ≤ M := by
  obtain ⟨b,hb⟩ := (compact_tile L H 0).bddAbove_image hf.continuousOn
  refine ⟨max b 0,le_max_right ..,fun z => ?_⟩
  obtain ⟨j,hj,_⟩ := rect_lift L H z
  have he := hp (z-periods L H j) j
  rw [sub_add_cancel] at he
  exact he.trans_le ((hb ⟨_,rect_sub L H 0 hj,rfl⟩).trans (le_max_left ..))

end FCI.Box
