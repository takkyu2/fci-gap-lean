module

public import FCI.MixedSeries
public import FCI.Centered
public import FCI.CoPair

/-!
# Covariant jets and their exact image expansion
-/

@[expose] public section
noncomputable section
open Real Finset
open scoped ComplexConjugate
namespace FCI.Box
open _root_.FCI.Frame JetSeries

def separation (L H : ℕ) (x y : ℂ) (j : Site) := y+periods L H j-x

theorem twistFactor_inc (L H : ℕ) (t : Twist) (j : Site) (y u : ℂ) :
    conj (twistFactor t L H j (y + conj u)) =
      conj (twistFactor t L H j y) * Complex.exp (periods L H j*u) := by
  simp only [twistFactor,map_mul,← Complex.exp_conj,periods_pos]
  rw [mul_assoc _ (Complex.exp _) (Complex.exp _),← Complex.exp_add]
  congr 2
  simp only [map_add,map_mul,starRingEnd_self_apply]
  ring

theorem image_increment (L H : ℕ) (t : Twist) (x y u s : ℂ) (j : Site) :
    shiftAmp x s * conj (shiftAmp y (conj u)) *
      imageTerm L H t j (x+s) (y+conj u) =
    kernelTerm (weightImage L H t x y j) (separation L H x y j) u s := by
  simp only [shiftAmp_eq,imageTerm,weightImage,twistFactor_inc,map_mul,Complex.conj_ofReal,
    ← Complex.exp_conj,map_neg,starRingEnd_self_apply,kernelTerm,separation,div_eq_mul_inv,
    mul_inv,← Complex.exp_neg]
  let a := (envelopeAt x:ℂ)*envelopeAt y*(conj (twistFactor t L H j y))⁻¹
  calc
    _ = a * (Complex.exp (-conj x*s) * Complex.exp (-y*u) *
        Complex.exp ((x+s)*conj (y+conj u+periods L H j)) * Complex.exp (-(periods L H j*u))) := by
          unfold a; ring
    _ = a * (Complex.exp (x*conj (y+periods L H j)) * Complex.exp (-(y+periods L H j-x)*u) *
        Complex.exp ((u+conj (y+periods L H j-x))*s)) := by
          simp only [← Complex.exp_add]
          congr 2
          simp only [map_add,map_sub,starRingEnd_self_apply]
          ring
    _ = _ := by unfold a; ring

variable {L H : ℕ}

def basisJet (t : Twist) (x : ℂ) (n : ℕ) (i : Index L H) :=
  iteratedDeriv n (slide x (basisRow t i)) 0

def overlapJet (L H : ℕ) (t : Twist) (x y : ℂ) (n k : ℕ) :=
  ∑ i : Index L H, basisJet t x n i * conj (basisJet t y k i)

variable [NeZero L] [NeZero H]

theorem separation_sum (L H : ℕ) [NeZero L] [NeZero H] (x y : ℂ) :
    Summable fun j => exp (-‖separation L H x y j‖^2/4) := by
  apply ((rho_sum.comp_injective (turn_inj L H)).mul_left
    (exp (‖x-y‖^2/4))).of_nonneg_of_le (fun j => (exp_pos _).le)
  intro j
  simp only [separation,periods_pos,Function.comp_apply,rho,← exp_add,exp_le_exp]
  have hh := norm_add_le (y+Z (turn L H j)-x) (x-y)
  rw [show y+Z (turn L H j)-x+(x-y)=Z (turn L H j) by abel] at hh
  nlinarith [sq_nonneg (‖y+Z (turn L H j)-x‖-‖x-y‖),
    pow_le_pow_left₀ (norm_nonneg _) hh 2]

theorem overlap_series (L H : ℕ) [NeZero L] [NeZero H] (t : Twist) (x y : ℂ) (n k : ℕ) :
    HasSum (fun j => weightImage L H t x y j * imageCoeff (separation L H x y j) n k)
      (overlapJet L H t x y n k) := by
  let a := fun z (i : Index L H) => slide z (basisRow t i)
  apply mixed_images (f := a x) (g := a y) (fun i => slide_diff (basis_diff t i) x)
    (fun i => slide_diff (basis_diff t i) y) (weight_norm L H t x y) (separation_sum L H x y)
  intro u s
  have h := (gram_images (L := L) (H := H) t (x+s) (y+conj u)).mul_left
    (shiftAmp x s * conj (shiftAmp y (conj u)))
  simp_rw [image_increment] at h
  have he : mixed (a x) (a y) u s = shiftAmp x s * conj (shiftAmp y (conj u)) *
      ∑ i : Index L H, basisRow t i (x+s)*conj (basisRow t i (y+conj u)) := by
    rw [mixed,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [a,reflect,Function.comp_apply,slide,map_mul,add_comm s x,add_comm (conj u) y]
    ring
  rw [he]
  exact h

end FCI.Box
