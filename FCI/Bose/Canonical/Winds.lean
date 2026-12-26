module

public import FCI.Bose.Canonical.Sample

/-!
# Normalized coherent Gram images in unit magnetic coordinates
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

def wind (L H : ℕ) : Site →+ ℂ where
  toFun j := small (periods (2*L) H j)
  map_zero' := by simp [small]
  map_add' a b := by simp [small,add_div]

theorem wind_eq (L H : ℕ) (j : Site) : wind L H j = small (pos (turn L H j)) := by
  rw [pos_turn,← periods_pos]
  rfl

theorem wind_large (L H : ℕ) (j : Site) : large (wind L H j) = periods (2*L) H j :=
  large_small _

theorem wind_sq (L H : ℕ) (j : Site) :
    ‖wind L H j‖^2 = ‖periods (2*L) H j‖^2/2 := norm_small _

theorem large_add (x y : ℂ) : large (x+y) = large x + large y := mul_add ..
theorem small_add (x y : ℂ) : small (x+y) = small x + small y := add_div ..
theorem small_sub (x y : ℂ) : small (x-y) = small x - small y := sub_div ..

def mult (t : Twist) (L H : ℕ) (j : Site) (x : ℂ) := seam t L H j (large x)

theorem mult_ne (L H : ℕ) (t : Twist) (j : Site) (x : ℂ) :
    mult t L H j x ≠ 0 := seam_nonzero L H t j (large x)

theorem mult_norm (t : Twist) (L H : ℕ) (j : Site) (x : ℂ) :
    ‖mult t L H j x‖ = exp (‖x+wind L H j‖^2/2 - ‖x‖^2/2) := by
  rw [mult,seam_norm,← periods_pos,← wind_large,← large_add,norm_large,norm_large]
  congr 1
  ring

def imageTerm (L H : ℕ) (t : Twist) (j : Site) (z w : ℂ) :=
  Complex.exp (z*conj (w+wind L H j)) / conj (mult t L H j w)

theorem scaled_image (L H : ℕ) (t : Twist) (j : Site) (z w : ℂ) :
    Bose.imageTerm L H t j (large z) (large w) = imageTerm L H t j z w := by
  rw [Bose.imageTerm,imageTerm,mult,pos_turn,← periods_pos,← wind_large,← large_add]
  congr 2
  rw [large,large,map_mul,scale_real]
  linear_combination z * conj (w+wind L H j) * scale_sq / 2

def windPhase (L H : ℕ) (t : Twist) (j : Site) (y : ℂ) :=
  (envelopeAt (y+wind L H j):ℂ) * mult t L H j y / envelopeAt y

def weightImage (L H : ℕ) (t : Twist) (x y : ℂ) (j : Site) :=
  (envelopeAt x:ℂ) * envelopeAt y * imageTerm L H t j x y

theorem wind_norm (L H : ℕ) (t : Twist) (j : Site) (y : ℂ) :
    ‖windPhase L H t j y‖ = 1 := by
  rw [windPhase,norm_div,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos (env_pos _),abs_of_pos (env_pos _),mult_norm,
    div_eq_iff (env_pos y).ne',one_mul,envelopeAt,envelopeAt,← exp_add]
  congr 1
  ring

theorem weight_lift (L H : ℕ) (t : Twist) (x y : ℂ) (j : Site) :
    weightImage L H t x y j =
      windPhase L H t j y * carrier x (y+wind L H j) := by
  have hu : conj (windPhase L H t j y) * windPhase L H t j y = 1 := by
    rw [Complex.conj_mul',wind_norm]; norm_num
  apply mul_left_cancel₀ (left_ne_zero_of_mul (hu.symm ▸ one_ne_zero))
  rw [← mul_assoc _ (windPhase ..),hu,one_mul,weightImage,imageTerm,
    windPhase,map_div₀,map_mul,Complex.conj_ofReal,Complex.conj_ofReal,carrier]
  have hn : conj (mult t L H j y) ≠ 0 := by simpa using mult_ne L H t j y
  have hy := Complex.ofReal_ne_zero.mpr (env_pos y).ne'
  field_simp

theorem weight_norm (L H : ℕ) (t : Twist) (x y : ℂ) (j : Site) :
    ‖weightImage L H t x y j‖ = exp (-‖y+wind L H j-x‖^2/2) := by
  rw [weight_lift,norm_mul,wind_norm,one_mul,carrier_norm]

theorem weight_origin (L H : ℕ) (t : Twist) (x y : ℂ) :
    weightImage L H t x y 0 = carrier x y := by
  rw [weight_lift,map_zero,add_zero]
  have he : windPhase L H t 0 y = 1 := by
    have h : turn L H 0 = 0 := by ext <;> simp [turn]
    have hn := Complex.ofReal_ne_zero.mpr (env_pos y).ne'
    simp [windPhase,mult,seam,h,parity,hn]
  rw [he,one_mul]


end FCI.Bose.Canonical
