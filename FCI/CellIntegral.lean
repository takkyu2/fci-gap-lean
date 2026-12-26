module

public import FCI.Domains
public import FCI.Signal

/-!
# Replacing the period rectangle by the union of cell representatives
-/

@[expose] public section
noncomputable section
open Real Finset MeasureTheory
namespace FCI.Box
open _root_.FCI.Frame Fock

def facet {L H : ℕ} (x : Cell L H) := (fun z => z - Z (loc x)) ⁻¹' rect 1 1 0

def mosaic (L H : ℕ) := ⋃ x ∈ (univ : Finset (Cell L H)), facet x

theorem facet_meas {L H : ℕ} (x : Cell L H) : MeasurableSet (facet x) :=
  (rect_meas ..).preimage (measurable_id.sub measurable_const)

theorem unit_lift (w : ℂ) : ∃! j : Site, w - Z j ∈ rect 1 1 0 := by
  have he (j) : periods 1 1 j = Z j := by simp [periods_pos,turn]
  simpa only [he] using rect_lift 1 1 w

variable {L H : ℕ} [NeZero L] [NeZero H]

theorem facet_disjoint {x y : Cell L H} (h : x ≠ y) : Disjoint (facet x) (facet y) := by
  rw [Set.disjoint_left]
  intro w hx hy
  have he : loc x = loc y := (unit_lift w).unique hx hy
  exact h (by simpa only [cellOf_loc] using congrArg (cellOf L H) he)

theorem mosaic_domain (L H : ℕ) [NeZero L] [NeZero H] :
    IsAddFundamentalDomain (periods L H).range (mosaic L H) volume := by
  apply IsAddFundamentalDomain.mk'
    (MeasurableSet.biUnion (countable_toSet univ) (fun _ _ => facet_meas _)).nullMeasurableSet
  intro w
  obtain ⟨z,hz,hu⟩ := unit_lift w
  let x := cellOf L H z
  let j := wind L H z
  have he : loc x + turn L H j = z := resolve L H z
  refine ⟨⟨periods L H (-j),⟨_,rfl⟩⟩,?_,?_⟩
  · apply Set.mem_biUnion (mem_univ x)
    change periods L H (-j) + w - Z (loc x) ∈ rect 1 1 0
    rw [map_neg,periods_pos]
    rw [← he,Z_add] at hz
    rwa [show -Z (turn L H j) + w - Z (loc x) = w-(Z (loc x)+Z (turn L H j)) by abel]
  · rintro ⟨_,i,rfl⟩ hi
    obtain ⟨y,hy⟩ := Set.mem_iUnion.mp hi
    obtain ⟨_,hy⟩ := Set.mem_iUnion.mp hy
    change periods L H i + w - Z (loc y) ∈ rect 1 1 0 at hy
    have hh : loc y - turn L H i = z := hu _ (by
      dsimp only
      rw [sub_eq_add_neg (loc y),Z_add,Z_neg]
      rw [periods_pos] at hy
      rwa [show w-(Z (loc y)+ -Z (turn L H i)) = Z (turn L H i)+w-Z (loc y) by abel])
    have hyx : y = x := by
      simpa only [map_sub,cellOf_loc,cellOf_turn,sub_zero] using congrArg (cellOf L H) hh
    rw [hyx,← he] at hh
    have ht : -turn L H i = turn L H j := add_left_cancel (by rw [← sub_eq_add_neg]; exact hh : loc x + -turn L H i = loc x + turn L H j)
    apply Subtype.ext
    change periods L H i = periods L H (-j)
    rw [map_neg,periods_pos,periods_pos,← ht,Z_neg,neg_neg]

theorem cell_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} (hc : Continuous f) (hf : ∀ z j, f (z + periods L H j) = f z) :
    ∫ z in tile L H 0, f z = ∑ x : Cell L H, ∫ z in tile 1 1 0, f (z+Z (loc x)) := by
  have he : ∀ (g : (periods L H).range) (x : ℂ), f (g +ᵥ x) = f x := by
    rintro ⟨_,j,rfl⟩ x
    change f (periods L H j + x) = _
    rw [add_comm,hf]
  have hi (x : Cell L H) : IntegrableOn f (facet x) := by
    apply (hc.continuousOn.integrableOn_compact (compact_tile 1 1 (Z (loc x)))).mono_set
    intro w hw
    have ht := rect_sub 1 1 0 hw
    change w - Z (loc x) ∈ tile 1 1 0 at ht
    simp only [mem_tile,Complex.sub_re,Complex.sub_im,Complex.zero_re,Complex.zero_im] at ht ⊢
    constructor <;> constructor <;> linarith
  rw [← setIntegral_congr_set (rect_ae L H 0),(rect_domain L H).setIntegral_eq
    (mosaic_domain L H) he,mosaic,integral_biUnion_finset _ (fun _ _ => facet_meas _)
      (fun _ _ _ _ h => facet_disjoint h) (fun x _ => hi x)]
  refine sum_congr rfl fun x _ => ?_
  rw [← (measurePreserving_add_right volume (Z (loc x))).setIntegral_preimage_emb
    (Homeomorph.addRight _).measurableEmbedding]
  have h : (fun z => z+Z (loc x)) ⁻¹' facet x = rect 1 1 0 := by
    ext; simp [facet]
  rw [h,setIntegral_congr_set (rect_ae ..)]

theorem contact_cells (t : Twist) (v : Space L H) :
    contact t v = 2/π * ∑ x, ∫ z in tile 1 1 0, reading .two t v x z := by
  simp_rw [reading_contact]
  exact congrArg (2/π * ·) (cell_integral (density_continuous t v) (density_periodic t v))

end FCI.Box
