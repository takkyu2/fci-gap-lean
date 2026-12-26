module

public import FCI.Bose.Arc.Panel

/-!
# The panel has the undeformed coherent Gram and its winding estimates
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical.Arc

section
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Panel L H} {x y z u : ℂ}
variable {v : Full L H K}

open JetSeries

def basisRow (t : Panel L H) (i : SiteId L H) (z : ℂ) := t.base i (large z)
def physical (t : Panel L H) (i : SiteId L H) (z : ℂ) := (contactScale:ℂ) * assay t i (large z)

theorem basis_diff (t : Panel L H) (i : SiteId L H) : Differentiable ℂ (basisRow t i) :=
  ((t.sheet i).entire).comp (by unfold large; fun_prop : Differentiable ℂ large)

theorem physical_diff (t : Panel L H) (i : SiteId L H) : Differentiable ℂ (physical t i) :=
  ((assay_diff t i).comp (by unfold large; fun_prop : Differentiable ℂ large)).const_mul _

theorem gram_images [NeZero L] [NeZero H] (t : Panel L H) (z w : ℂ) :
    HasSum (fun j => imageTerm L H t j z w)
      (∑ i : SiteId L H, basisRow t i z * conj (basisRow t i w)) := by
  unfold basisRow
  rw [t.kernel]
  exact (Bose.gram_images (L := L) (H := H) t (large z) (large w)).congr_fun
    (fun j => (scaled_image L H t j z w).symm)

def basisJet (t : Panel L H) (x : ℂ) (n : ℕ) (i : SiteId L H) :=
  iteratedDeriv n (slide x (basisRow t i)) 0

def overlapJet (L H : ℕ) (t : Panel L H) (x y : ℂ) (n k : ℕ) :=
  ∑ i : SiteId L H, basisJet t x n i * conj (basisJet t y k i)

variable [NeZero L] [NeZero H]

theorem overlap_series (L H : ℕ) [NeZero L] [NeZero H] (t : Panel L H) (x y : ℂ) (n k : ℕ) :
    HasSum (fun j => weightImage L H t x y j * imageCoeff (separation L H x y j) n k)
      (overlapJet L H t x y n k) := by
  let a := fun z (i : SiteId L H) => slide z (basisRow t i)
  apply mixed_images (f := a x) (g := a y) (fun i => slide_diff (basis_diff t i) x)
    (fun i => slide_diff (basis_diff t i) y) (weight_norm L H t x y) (separation_sum L H x y)
  intro u s
  have h := (gram_images (L := L) (H := H) t (x+s) (y+conj u)).mul_left
    (shiftAmp x s * conj (shiftAmp y (conj u)))
  simp_rw [image_increment] at h
  have he : mixed (a x) (a y) u s = shiftAmp x s * conj (shiftAmp y (conj u)) *
      ∑ i : SiteId L H, basisRow t i (x+s)*conj (basisRow t i (y+conj u)) := by
    rw [mixed,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [a,reflect,Function.comp_apply,slide,map_mul,add_comm s x,add_comm (conj u) y]
    ring
  rw [he]
  exact h
end

section
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Panel L H} {x y z u : ℂ}
variable {v : Full L H K}

open JetSeries
variable [NeZero L] [NeZero H]

theorem overlap_error (hl : m ≤ L) (hh : m ≤ H) (t : Panel L H) (x y : ℂ) (n k : ℕ) :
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


omit [NeZero L] [NeZero H] in
theorem jet_zero (t : Panel L H) (x : ℂ) (i : SiteId L H) :
    basisJet t (small x) 0 i = basis L H t x i := by
  rw [basisJet,iteratedDeriv_zero,slide_base,basisRow,large_small,basis]

omit [NeZero L] [NeZero H] in
theorem pristine_eq (t : Panel L H) (x y : ℂ) :
    pristine (basis L H t) (x,y) = overlapJet L H t (small x) (small y) 0 0 := by
  simp only [overlapJet,jet_zero,pristine,kernel]

theorem base_bound (hl : m ≤ L) (hh : m ≤ H) (θ : Panel L H) (x y : ℂ) :
    ‖pristine (basis L H θ) (x,y) - carrier (small x) (small y)‖ ≤
      windingError (m/2) 0 0 * exp (‖y-x‖^2/8) := by
  rw [pristine_eq]
  have he := overlap_error hl hh θ (small x) (small y) 0 0
  rw [← small_sub,norm_small,coeff_base,pow_zero,mul_one] at he
  convert he using 3
  ring
end

end FCI.Bose.Canonical.Arc
