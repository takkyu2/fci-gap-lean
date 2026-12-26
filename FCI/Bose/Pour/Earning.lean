module

public import FCI.Bose.Pour.Radii

/-!
# A strictly positive charge increment for every large enough scale
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Pour
open Fock Box MeasureTheory
open _root_.FCI.Frame
variable {L H n m : ℕ} {θ : Twist} {z w c : ℂ} {r R : ℝ} {ψ : Space L H}
variable {x y : Cell L H} {p : Orb (Cell L H)}

variable [NeZero L] [NeZero H]
open Grid
variable {U : Finset ℂ} {j : ℕ}

theorem Cover.site_credit (h : Cover U) (hn : Enough U n) (c : ℂ) :
    ∃ K ≥ (0:ℝ), c ∈ U → ∀ {L H : ℕ} [NeZero L] [NeZero H], Fits n L H →
      ∀ (t : Twist) (v : Space L H),
      (Grid.radius n)^2/1000 * (∑ x, ‖field t v x c‖^2) ≤
        credit c n t v + 3200*sense U t v + K * Canonical.spinHigh t v := by
  by_cases hc : c ∈ U
  · choose C hC hh using h.gain_one hn hc
    refine ⟨∑ j ∈ shells n, Grid.factor j*C j,
      sum_nonneg fun j _ => mul_nonneg (factor_pos _).le (hC j),fun _ {L H} _ _ hf t v => ?_⟩
    have hp := hn.base.pos
    have ht := sum_le_sum (s := shells n) fun j hj =>
      mul_le_mul_of_nonneg_left (hh j hj hf t v) (Grid.factor_pos j).le
    simp only [mul_add _ (_+_) _,mul_add (Grid.factor _) (earning ..),
      ← mul_assoc (Grid.factor _) _ (Canonical.spinHigh ..),
      ← mul_assoc (Grid.factor _) _ (∑ x, ‖field t v x c‖^2)] at ht
    rw [← sum_mul,sum_add_distrib,sum_add_distrib,← sum_mul,← sum_mul] at ht
    have he := mul_le_mul_of_nonneg_right (shell_area hp)
      (sum_nonneg (s := univ) (fun x _ => sq_nonneg ‖field t v x c‖))
    unfold credit
    linarith only [he,ht,mul_le_mul_of_nonneg_right (factors hp) (sense_nn t v U)]
  · exact ⟨0,le_rfl,fun h => (hc h).elim⟩

theorem Cover.total_gain (h : Cover U) (hn : Enough U n) :
    ∃ K ≥ (0:ℝ), ∀ {L H : ℕ} [NeZero L] [NeZero H], Fits n L H →
      ∀ (t : Twist) (v : Space L H), (Grid.radius n)^2/2000 * sense U t v ≤
      reward U n t v + K * Canonical.spinHigh t v := by
  choose C hC hh using h.site_credit hn
  refine ⟨∑ c ∈ U, C c,sum_nonneg fun _ _ => hC _,fun {L H} _ _ hf t v => ?_⟩
  have ht := sum_le_sum (s := U) fun c hc => hh c hc hf t v
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← sum_mul] at ht
  have hc := mul_le_mul_of_nonneg_right hn.price (sense_nn t v U)
  unfold reward
  change (Grid.radius n)^2/1000 * sense U t v ≤ _ at ht
  linarith only [hc,ht]

def share : ℝ := 1/4000

theorem share_pos : 0 < share := by norm_num [share]

def score (U : Finset ℂ) (n : ℕ) (t : Twist) (v : Space L H) :=
  ((Grid.radius n)^2)⁻¹ * reward U n t v - share * sense U t v

theorem Cover.earned (h : Cover U) (hn : Enough U n) :
    ∃ K ≥ (0:ℝ), ∀ {L H : ℕ} [NeZero L] [NeZero H], Fits n L H →
      ∀ (t : Twist) (v : Space L H), share * sense U t v ≤
        score U n t v + K * Canonical.spinHigh t v := by
  obtain ⟨C,hC,hc⟩ := h.total_gain hn
  have hr := Grid.radius_pos hn.base.pos
  refine ⟨((Grid.radius n)^2)⁻¹ * C,by positivity,fun {L H} _ _ hf t v => ?_⟩
  have ht := hc hf t v
  rw [score,share]
  field_simp
  linarith only [ht]

end FCI.Bose.Pour
