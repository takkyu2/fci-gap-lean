module

public import FCI.Wrap
public import Mathlib.MeasureTheory.Group.FundamentalDomain

/-!
# Exact integration on the sheared triangular torus

Use a half-open representative to remove ambiguity at the edges. The
compact rectangle in the definition of the contact differs by a null set.
-/

@[expose] public section
noncomputable section
open Real Finset MeasureTheory
namespace FCI.Box
open _root_.FCI.Frame

def rect (L H : ℕ) (z : ℂ) : Set ℂ :=
  Complex.measurableEquivRealProd ⁻¹'
    (Set.Ico z.re (z.re+width L) ×ˢ Set.Ico z.im (z.im+height H))

theorem rect_mem {L H : ℕ} {z w : ℂ} :
    w ∈ rect L H z ↔
      (z.re ≤ w.re ∧ w.re < z.re+width L) ∧ (z.im ≤ w.im ∧ w.im < z.im+height H) := Iff.rfl

theorem rect_meas (L H : ℕ) (z : ℂ) : MeasurableSet (rect L H z) :=
  (measurableSet_Ico.prod measurableSet_Ico).preimage Complex.measurableEquivRealProd.measurable

theorem rect_sub (L H : ℕ) (z : ℂ) : rect L H z ⊆ tile L H z :=
  fun _ hw => mem_tile.mpr
    ⟨⟨hw.1.1,hw.1.2.le⟩,⟨hw.2.1,hw.2.2.le⟩⟩

theorem rect_ae (L H : ℕ) (z : ℂ) : rect L H z =ᵐ[volume] tile L H z := by
  apply ae_eq_of_subset_of_measure_ge (rect_sub ..) _ (rect_meas ..).nullMeasurableSet
    (compact_tile ..).measure_lt_top.ne
  rw [tile,rect,Complex.volume_preserving_equiv_real_prod.measure_preimage
      (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
    Complex.volume_preserving_equiv_real_prod.measure_preimage
      (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet]
  change (volume.prod volume) (_ ×ˢ _) ≤ (volume.prod volume) (_ ×ˢ _)
  rw [Measure.prod_prod,Measure.prod_prod,Real.volume_Icc,Real.volume_Icc,Real.volume_Ico,
    Real.volume_Ico]

def periods (L H : ℕ) : Site →+ ℂ where
  toFun j := Z (turn L H j)
  map_zero' := by simp [turn,show ((0,0) : Site) = 0 by rfl]
  map_add' i j := by
    rw [← Z_add]
    congr 1
    ext <;> simp [turn,mul_add]

theorem periods_pos (L H : ℕ) (j : Site) : periods L H j = Z (turn L H j) := rfl

theorem floor_part {u : ℝ} (hu : 0 < u) (x : ℝ) (i : ℤ) :
    (0 ≤ x - u*i ∧ x - u*i < u) ↔ i = ⌊x/u⌋ := by
  rw [eq_comm,Int.floor_eq_iff,le_div_iff₀ hu,div_lt_iff₀ hu]
  constructor <;> intro h <;> constructor <;> linarith

variable (L H : ℕ) [NeZero L] [NeZero H]

theorem rect_lift (w : ℂ) : ∃! j : Site, w - periods L H j ∈ rect L H 0 := by
  let b : ℤ := ⌊w.im / height H⌋
  let a' := fun (i : ℤ) => w.re - a*H*i/2
  have he (j : Site) : w - periods L H j ∈ rect L H 0 ↔
      j.1 = ⌊a' j.2/width L⌋ ∧ j.2 = b := by
    rw [rect_mem,← floor_part (width_pos L)]
    unfold b
    rw [← floor_part (height_pos H)]
    have h₁ : (w - periods L H j).re = a' j.2 - width L*j.1 := by
      simp [periods_pos,turn,Z,a',width]; ring
    have h₂ : (w - periods L H j).im = w.im - height H*j.2 := by
      simp [periods_pos,turn,Z,height]; ring
    simp only [h₁,h₂,Complex.zero_re,Complex.zero_im,zero_add]
  refine ⟨(⌊a' b/width L⌋,b),(he _).mpr ⟨rfl,rfl⟩,fun j hj => ?_⟩
  obtain ⟨h₁,h₂⟩ := (he j).mp hj
  exact Prod.ext (h₁.trans (by rw [h₂])) h₂

instance period_countable : Countable (periods L H).range :=
  Set.countable_range (periods L H)

theorem rect_domain :
    IsAddFundamentalDomain (periods L H).range (rect L H 0) volume := by
  apply IsAddFundamentalDomain.mk' (rect_meas ..).nullMeasurableSet
  intro w
  obtain ⟨j,hj,hu⟩ := rect_lift L H w
  refine ⟨⟨periods L H (-j),⟨_,rfl⟩⟩,?_,?_⟩
  · change periods L H (-j) + w ∈ _
    rw [map_neg,neg_add_eq_sub]
    exact hj
  · rintro ⟨_,i,rfl⟩ hi
    change periods L H i + w ∈ _ at hi
    have he : -i = j := hu _ (by dsimp only; rw [map_neg,sub_neg_eq_add,add_comm]; exact hi)
    apply Subtype.ext
    change periods L H i = periods L H (-j)
    rw [← he,neg_neg]

theorem periods_injective : Function.Injective (periods L H) := by
  intro j k he
  have hi := Z_injective he
  exact Prod.ext (mul_left_cancel₀ (by exact_mod_cast NeZero.ne L : (L:ℤ) ≠ 0)
    (congrArg Prod.fst hi)) (mul_left_cancel₀ (by exact_mod_cast NeZero.ne H : (H:ℤ) ≠ 0)
      (congrArg Prod.snd hi))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem tile_unfold {f : ℂ → E} (hf : Integrable f) :
    ∫ z, f z = ∑' j, ∫ z in tile L H 0, f (z + periods L H j) := by
  let e : Site ≃ (periods L H).range := Equiv.ofInjective (periods L H) (periods_injective L H)
  rw [(rect_domain L H).integral_eq_tsum'' _ hf,← e.tsum_eq]
  apply tsum_congr
  intro j
  rw [setIntegral_congr_set (rect_ae L H 0)]
  change ∫ z in tile L H 0, f (periods L H j + z) = _
  simp only [add_comm (periods L H j)]

theorem shifted_rect (a : ℂ) :
    IsAddFundamentalDomain (periods L H).range ((fun x => x+a) ⁻¹' rect L H 0) volume := by
  apply IsAddFundamentalDomain.mk' ((rect_meas ..).preimage
    (show Measurable (fun x : ℂ => x+a) from measurable_id.add measurable_const)).nullMeasurableSet
  intro w
  have he := rect_lift L H (w+a)
  obtain ⟨j,hj,hu⟩ := he
  refine ⟨⟨periods L H (-j),⟨_,rfl⟩⟩,?_,?_⟩
  · change periods L H (-j) + w + a ∈ rect L H 0
    rw [add_assoc,map_neg,neg_add_eq_sub]
    exact hj
  · rintro ⟨_,i,rfl⟩ hi
    change periods L H i + w + a ∈ rect L H 0 at hi
    have he : -i = j := hu _ (by
      dsimp only
      rw [map_neg,sub_neg_eq_add,add_comm,← add_assoc]
      exact hi)
    apply Subtype.ext
    change periods L H i = periods L H (-j)
    rw [← he,neg_neg]

theorem tile_shift {f : ℂ → E} (hf : ∀ z j, f (z + periods L H j) = f z) (a : ℂ) :
    ∫ z in tile L H 0, f (z+a) = ∫ z in tile L H 0, f z := by
  rw [← setIntegral_congr_set (rect_ae L H 0),← setIntegral_congr_set (rect_ae L H 0) (f := f)]
  have he : ∀ (g : (periods L H).range) (x : ℂ), f ((g +ᵥ x) + a) = f (x+a) := by
    rintro ⟨_,j,rfl⟩ x
    change f (periods L H j + x + a) = _
    rw [add_assoc,add_comm (periods L H j),hf]
  rw [(rect_domain L H).setIntegral_eq (shifted_rect L H a) (f := fun x => f (x+a)) he]
  exact (measurePreserving_add_right volume a).setIntegral_preimage_emb
    (Homeomorph.addRight a).measurableEmbedding f _

end FCI.Box
