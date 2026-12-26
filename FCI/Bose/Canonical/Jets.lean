module

public import FCI.Bose.Canonical.Winds

/-!
# All coherent-jet kernels as an exact winding series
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

def separation (L H : ℕ) (x y : ℂ) (j : Site) := y+wind L H j-x

theorem mult_inc (L H : ℕ) (t : Twist) (j : Site) (y u : ℂ) :
    conj (mult t L H j (y + conj u)) =
      conj (mult t L H j y) * Complex.exp (wind L H j * u) := by
  simp only [mult,seam,map_mul,← Complex.exp_conj,wind_eq]
  rw [mul_assoc _ (Complex.exp _) (Complex.exp _),← Complex.exp_add]
  congr 2
  simp only [map_add,map_mul,map_div₀,map_ofNat,starRingEnd_self_apply,large,scale_real,small]
  field_simp [scale_ne]
  ring_nf
  rw [scale_sq]
  ring

theorem image_increment (L H : ℕ) (t : Twist) (x y u s : ℂ) (j : Site) :
    shiftAmp x s * conj (shiftAmp y (conj u)) *
      imageTerm L H t j (x+s) (y+conj u) =
    kernelTerm (weightImage L H t x y j) (separation L H x y j) u s := by
  simp only [shiftAmp_eq,imageTerm,weightImage,mult_inc,map_mul,Complex.conj_ofReal,
    ← Complex.exp_conj,map_neg,starRingEnd_self_apply,kernelTerm,separation,div_eq_mul_inv,
    mul_inv,← Complex.exp_neg]
  let a := (envelopeAt x:ℂ)*envelopeAt y*(conj (mult t L H j y))⁻¹
  calc
    _ = a * (Complex.exp (-conj x*s) * Complex.exp (-y*u) *
        Complex.exp ((x+s)*conj (y+conj u+wind L H j)) * Complex.exp (-(wind L H j*u))) := by
          unfold a; ring
    _ = a * (Complex.exp (x*conj (y+wind L H j)) * Complex.exp (-(y+wind L H j-x)*u) *
        Complex.exp ((u+conj (y+wind L H j-x))*s)) := by
          simp only [← Complex.exp_add]
          congr 2
          simp only [map_add,map_sub,starRingEnd_self_apply]
          ring
    _ = _ := by unfold a; ring


def basisRow (t : Twist) (i : SiteId L H) (z : ℂ) := Bose.basisRow t i (large z)
def physical (t : Twist) (i : SiteId L H) (z : ℂ) := (contactScale:ℂ) * assay t i (large z)

theorem basis_diff (t : Twist) (i : SiteId L H) : Differentiable ℂ (basisRow t i) :=
  (Bose.basis_diff t i).comp (by unfold large; fun_prop : Differentiable ℂ large)

theorem physical_diff (t : Twist) (i : SiteId L H) : Differentiable ℂ (physical t i) :=
  ((assay_diff t i).comp (by unfold large; fun_prop : Differentiable ℂ large)).const_mul _

theorem gram_images [NeZero L] [NeZero H] (t : Twist) (z w : ℂ) :
    HasSum (fun j => imageTerm L H t j z w)
      (∑ i : SiteId L H, basisRow t i z * conj (basisRow t i w)) := by
  exact (Bose.gram_images (L := L) (H := H) t (large z) (large w)).congr_fun
    (fun j => (scaled_image L H t j z w).symm)

def basisJet (t : Twist) (x : ℂ) (n : ℕ) (i : SiteId L H) :=
  iteratedDeriv n (slide x (basisRow t i)) 0

def overlapJet (L H : ℕ) (t : Twist) (x y : ℂ) (n k : ℕ) :=
  ∑ i : SiteId L H, basisJet t x n i * conj (basisJet t y k i)

variable [NeZero L] [NeZero H]

theorem separation_sum (L H : ℕ) [NeZero L] [NeZero H] (x y : ℂ) :
    Summable fun j => exp (-‖separation L H x y j‖^2/4) := by
  apply ((rho_sum.comp_injective (turn_inj (2*L) H)).mul_left
    (exp (‖x-y‖^2/4))).of_nonneg_of_le (fun j => (exp_pos _).le)
  intro j
  simp only [separation,Function.comp_apply,rho,← exp_add,exp_le_exp]
  have hh := norm_add_le (y+wind L H j-x) (x-y)
  rw [show y+wind L H j-x+(x-y)=wind L H j by abel] at hh
  rw [← periods_pos,show ‖periods (2*L) H j‖^2 = 2*‖wind L H j‖^2 by rw [wind_sq]; ring]
  nlinarith [sq_nonneg (‖y+wind L H j-x‖-‖x-y‖),
    pow_le_pow_left₀ (norm_nonneg _) hh 2]

theorem overlap_series (L H : ℕ) [NeZero L] [NeZero H] (t : Twist) (x y : ℂ) (n k : ℕ) :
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


end FCI.Bose.Canonical
