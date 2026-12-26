module

public import FCI.Bose.Canonical.Jets

/-!
# The scaled winding correction for every derivative order
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Twist} {x y z u : ℂ}
variable {v : Full L H K}

open JetSeries
variable [NeZero L] [NeZero H]

theorem wind_size (hl : m ≤ L) (hh : m ≤ H) {j : Site} (hj : j ≠ 0) :
    (↑(m/2:ℕ):ℝ) ≤ ‖wind L H j‖ := by
  have hp := winding_size (by omega : m ≤ 2*L) hh hj
  have hs := Nat.cast_le (α := ℝ) |>.mpr (show m/2*2 ≤ m by omega)
  push_cast at hs
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [wind_sq]
  nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ (↑(m/2:ℕ):ℝ)*2) hs 2,
    pow_le_pow_left₀ (Nat.cast_nonneg _) hp 2]

theorem overlap_error (hl : m ≤ L) (hh : m ≤ H) (t : Twist) (x y : ℂ) (n k : ℕ) :
    ‖overlapJet L H t x y n k - carrier x y * imageCoeff (y-x) n k‖ ≤
      windingError (m/2) n k * exp (‖y-x‖^2/4) := by
  let b := (k.factorial:ℝ) * JetSeries.price 1 n * exp (-(↑(m/2:ℕ):ℝ)^2/10) * exp (‖y-x‖^2/4)
  have hb : 0 ≤ b := by unfold b JetSeries.price; positivity
  have hs := (overlap_series L H t x y n k).sub (hasSum_ite_eq (0:Site)
    (carrier x y * imageCoeff (y-x) n k))
  refine le_trans (hs.norm_le_of_bounded
    ((rho_sum.comp_injective (turn_inj (2*L) H)).hasSum.mul_left b) ?_) ?_
  · intro j
    simp only [Function.comp_apply]
    by_cases hj : j = 0
    · simp only [hj,weight_origin,separation,map_zero,add_zero,ite_true,sub_self,norm_zero]
      exact mul_nonneg hb (exp_pos _).le
    rw [ite_eq_right hj,sub_zero]
    refine (bound_image (r := separation L H x y j) (weight_norm L H t x y j) n k).trans ?_
    have hp := wind_size hl hh hj
    have ht := norm_sub_le (separation L H x y j) (y-x)
    rw [show separation L H x y j-(y-x) = wind L H j by unfold separation; abel] at ht
    simp only [b,rho,← periods_pos,
      show ‖periods (2*L) H j‖^2 = 2*‖wind L H j‖^2 by rw [wind_sq]; ring,
      mul_assoc,← exp_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    rw [exp_le_exp]
    nlinarith only [sq_nonneg (‖separation L H x y j‖-‖y-x‖),
      pow_le_pow_left₀ (norm_nonneg _) ht 2,pow_le_pow_left₀ (Nat.cast_nonneg _) hp 2,
      sq_nonneg ‖wind L H j‖]
  · exact (mul_le_mul_of_nonneg_left (rho_wind (2*L) H) hb).trans_eq
      (by unfold b windingError; ring)


theorem vanishing (n k : ℕ) :
    Tendsto (fun m : ℕ => windingError (m/2) n k) atTop (𝓝 0) :=
  (windingError_zero n k).comp (tendsto_atTop.mpr fun b => eventually_atTop.mpr
    ⟨2*b,fun a ha => by change b ≤ a/2; omega⟩)

omit [NeZero L] [NeZero H] in
theorem jet_zero (t : Twist) (x : ℂ) (i : SiteId L H) :
    basisJet t (small x) 0 i = basis L H t x i := by
  rw [basisJet,iteratedDeriv_zero,slide_base,basisRow,large_small,basis]

omit [NeZero L] [NeZero H] in
theorem pristine_eq (t : Twist) (x y : ℂ) :
    pristine (basis L H t) (x,y) = overlapJet L H t (small x) (small y) 0 0 := by
  simp only [overlapJet,jet_zero,pristine,kernel]

theorem base_bound (hl : m ≤ L) (hh : m ≤ H) (θ : Twist) (x y : ℂ) :
    ‖pristine (basis L H θ) (x,y) - carrier (small x) (small y)‖ ≤
      windingError (m/2) 0 0 * exp (‖y-x‖^2/8) := by
  rw [pristine_eq]
  have he := overlap_error hl hh θ (small x) (small y) 0 0
  rw [← small_sub,norm_small,coeff_base,pow_zero,mul_one] at he
  convert he using 3
  ring

end FCI.Bose.Canonical
