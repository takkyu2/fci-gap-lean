module

public import FCI.Bose.Arc.Range
public import FCI.Bose.Net.Core

/-!
# Uniform localization before choosing box, position or displacement
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical.Arc
open Box MeasureTheory Hol
open _root_.FCI.Frame
open Matrix
variable {L H : ℕ} {t : Twist} {z w : ℂ}
open Fock (Orb Hopping)
variable {r C B s δ : ℝ} [NeZero L] [NeZero H]

theorem density_fold (t : Twist) : density L H t = Box.fold L H t Bose.gram := by
  have e : diag L H t * blocks (fibre t band) = blocks (fibre t Bose.gram) := by
    apply Matrix.ext
    rintro ⟨i,a⟩ ⟨j,b⟩
    rw [diag,diagonal_mul]
    simp only [blocks,of_apply,level,momentum,fibre]
    split
    · rw [band,Matrix.smul_apply,smul_eq_mul,mul_inv_cancel_left₀
        (Complex.ofReal_ne_zero.mpr (denominator _ _).ne')]
    · rw [mul_zero]
  simp only [density,meter,Bose.plane,Box.fold,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (U L H t)ᴴ,unitary',Matrix.one_mul,← Matrix.mul_assoc (diag L H t),e]

open Harmonic

omit [NeZero L] [NeZero H] in
theorem density_fast (h : DecayRate r) :
    ∃ C ≥ (0:ℝ), ∀ {L H : ℕ} [NeZero L] [NeZero H] (t : Twist), Fast (r/2) C (density L H t) := by
  have he (i j : Fin 2) : ∃ C, Budget r C (fun t => Bose.gram t.1 t.2 i j) :=
    ((Local.const _ (weightAt i)).mul h.pos.le
      (period_budget h.cap (le_refl ‖subsite i‖) j).locality).budget
  choose C hc using he
  have hn (i j) := (hc i j).nn
  refine ⟨∑ i, ∑ j, C i j,sum_nonneg fun _ _ => sum_nonneg fun _ _ => hn _ _,
    fun {L H} _ _ t i j => ?_⟩
  have hu : C i.2 j.2 ≤ ∑ a, ∑ b, C a b :=
    (single_le_sum (f:=C i.2) (fun _ _ => hn _ _) (mem_univ _)).trans
      (single_le_sum (f:=fun a => ∑ b, C a b) (fun _ _ => sum_nonneg fun _ _ => hn _ _)
        (mem_univ _))
  rw [density_fold,fold_entry,mul_comm _ (Box.decay _ _ _)]
  exact entry_decay h.pos.le ((hc i.2 j.2).mono hu) t i.1 j.1

omit [NeZero L] [NeZero H] in
theorem core_fast (h : DecayRate r) (R : ℝ) :
    ∃ C ≥ (0:ℝ), ∀ {L H : ℕ} [NeZero L] [NeZero H] (t : Twist) (u : ℂ), ‖u‖ ≤ R →
      ∀ i j : Index L H, ‖Net.core t i j u‖ ≤ C * Box.decay (r/2) i.1 j.1 := by
  obtain ⟨C,hC,hf⟩ := Pour.beam_root h (2+R)
  refine ⟨1/2 * exp (R^2/4) * C,by positivity,fun {L H} _ _ t u hu i j => ?_⟩
  have he : ‖subsite i.2+u‖ ≤ 2+R :=
    (norm_add_le ..).trans (add_le_add (Net.subsite_norm _) hu)
  rw [Net.core_size,mul_assoc _ C]
  refine mul_le_mul (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num))
    (hf t i.1 _ he j) (norm_nonneg _) (by positivity)
  linarith [pow_le_pow_left₀ (norm_nonneg _) hu 2,sq_nonneg ‖subsite i.2+u‖]

omit [NeZero L] [NeZero H] in
theorem shift_fast (h : DecayRate r) (R : ℝ) :
    ∃ C ≥ (0:ℝ), ∀ {L H : ℕ} [NeZero L] [NeZero H] (t : Twist) (u : ℂ), ‖u‖ ≤ R →
      Fast (r/2) C (shift L H t u) := by
  obtain ⟨C,hC,hf⟩ := core_fast h R
  refine ⟨C,hC,fun {L H} _ _ t u hu i j => ?_⟩
  rw [shift,of_apply,Net.shifted_eq,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (Net.radial_le ..)).trans (hf t u hu i j)

omit [NeZero L] [NeZero H] in
theorem switching (R : ℝ) :
    ∃ δ > (0:ℝ), ∀ {L H : ℕ} [NeZero L] [NeZero H] (t η : Twist)
      (p q : Mask L H) (u : ℂ) (g : Gauge L H), ‖u‖ ≤ R → Bose.Sends L H t η u →
      Balanced δ p q → (∀ i, ‖g i‖ = 1) → Covered t (layers t p q u g) := by
  obtain ⟨r,hr⟩ := some_decay
  obtain ⟨C,hC,h⟩ := density_fast hr
  obtain ⟨B,hB,h'⟩ := shift_fast hr R
  let M := B*C*rowSum (r/2/2) 1
  have hm : 0 ≤ M := mul_nonneg (mul_nonneg hB hC) (rowSum_nn (by norm_num))
  have hp := half_pos hr.pos
  obtain ⟨δ,hs⟩ := slack_exists (half_pos hp) (add_nonneg hC hm)
  refine ⟨δ,hs.2.2.1,fun {L H} _ _ t η p q u g hu hη hq hg => hs.cover
    ((h t).mono (half_le_self hp.le) hC (le_add_of_nonneg_right hm)) ?_ hη hq hg⟩
  exact ((h' t u hu).prod (h t) hp hB hC).mono le_rfl hm (le_add_of_nonneg_left hC)

end FCI.Bose.Canonical.Arc
