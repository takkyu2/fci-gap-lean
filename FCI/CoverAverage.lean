module

public import FCI.Bootstrap

/-!
# Controlling the integrated physical contact by the finite net

Choose one lift of each cell in the period rectangle. All translated
integration domains lie in its difference rectangle. The area factor
four is harmless and does not use an aspect ratio.
-/

@[expose] public section
noncomputable section
open Real Finset MeasureTheory
namespace FCI.Box
open Fock _root_.FCI.Frame

def spread (L H : ℕ) := tile (2*L) (2*H) ⟨-width L,-height H⟩

variable {L H : ℕ} [NeZero L] [NeZero H] {U : Finset ℂ}

omit [NeZero L] [NeZero H] in
theorem spread_sub {z : ℂ} (hz : z ∈ tile L H 0) :
    (fun w => w+z) ⁻¹' tile L H 0 ⊆ spread L H := by
  intro w hw
  change w+z ∈ tile L H 0 at hw
  simp only [spread,mem_tile,Complex.add_re,Complex.add_im,Complex.zero_re,Complex.zero_im,
    width,height,Nat.cast_mul,Nat.cast_ofNat] at *
  constructor <;> constructor <;> linarith

theorem lift_reading (t : Twist) (v : Space L H) (x : Cell L H) :
    ∃ z ∈ tile L H 0, ∀ w, density t v (w+z) = reading .two t v x w := by
  obtain ⟨j,hj⟩ := cover_tile L H 0 (Z (loc x))
  rw [zero_add] at hj
  refine ⟨_,shift_back hj,fun w => ?_⟩
  rw [reading_contact,← density_periodic t v (w+(Z (loc x)-Z (turn L H j))) j]
  congr 1
  abel

theorem contact_copy (t : Twist) (v : Space L H) (x : Cell L H) :
    ∫ z in tile L H 0, density t v z ≤ ∫ z in spread L H, reading .two t v x z := by
  obtain ⟨z,hz,he⟩ := lift_reading t v x
  have hme : MeasurableEmbedding (fun w => w+z) :=
    (Homeomorph.addRight z).measurableEmbedding
  rw [← (measurePreserving_add_right volume z).setIntegral_preimage_emb hme]
  simp only [he]
  exact setIntegral_mono_set
    (ContinuousOn.integrableOn_compact (compact_tile ..) (reading_cont .two t v x).continuousOn)
    (Filter.Eventually.of_forall (reading_nn .two t v x))
    (Filter.Eventually.of_forall (fun _ => @spread_sub L H z hz _))

theorem Net.contact_le (h : Net U) (t : Twist) (v : Space L H) :
    contact t v ≤ 8 * netFactor * sense U .two t v := by
  have he := sum_le_sum (s := univ) fun x _ => contact_copy t v x
  have hi (x : Cell L H) : IntegrableOn (reading .two t v x) (spread L H) :=
    ContinuousOn.integrableOn_compact (compact_tile ..) (reading_cont .two t v x).continuousOn
  rw [sum_const,card_univ,show Fintype.card (Cell L H) = L*H by simp [Cell],
    nsmul_eq_mul,Nat.cast_mul,← integral_finsetSum _ (f := reading .two t v) (fun x _ => hi x)] at he
  have hs : IsCompact (spread L H) := compact_tile ..
  have hx := setIntegral_mono_on (μ := volume) (g := fun _ => netFactor * sense U .two t v)
    (ContinuousOn.integrableOn_compact hs (signal_cont .two t v).continuousOn)
    (ContinuousOn.integrableOn_compact hs continuous_const.continuousOn) hs.measurableSet
    (fun z _ => h.bound .two t v z)
  have ht := he.trans hx
  rw [setIntegral_const,spread,area,smul_eq_mul] at ht
  push_cast at ht
  have hl : 0 < (L:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  have hh : 0 < (H:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  rw [contact,div_mul_eq_mul_div,div_le_iff₀ pi_pos]
  apply le_of_mul_le_mul_left _ (mul_pos hl hh)
  linarith only [ht]

theorem Net.aux_meter (h : Net U) (t : Twist) (v : Space L H) :
    aux t v ≤ (1+8*netFactor) * meter U t v := by
  have he : excessCost t v ≤ residual t v := le_add_of_nonneg_right (samples_nonneg ..)
  unfold aux meter
  linarith only [h.contact_le t v,he,sense_nn .two t v U,
    mul_nonneg netFactor_pos.le (residual_nn t v)]

end FCI.Box
