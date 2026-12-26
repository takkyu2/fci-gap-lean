module

public import FCI.Bose.Arc.Diagonal

/-!
# The one-particle density in physical coordinates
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

abbrev Index (L H : ℕ) := Orb (Cell L H)
abbrev Mono (L H : ℕ) := Hopping (Cell L H)
abbrev Lift (L H : ℕ) := Matrix (SiteId L H) (Index L H) ℂ
abbrev Drop (L H : ℕ) := Matrix (Index L H) (SiteId L H) ℂ

def read (L H : ℕ) (t : Twist) (z : ℂ) (i : Index L H) := Bose.assay t i z
def level (t : Twist) (i : Index L H) :=
  normalizer (momentum t i.1).1 (momentum t i.1).2

def diag (L H : ℕ) (t : Twist) : Mono L H := Matrix.diagonal (fun i => (level t i:ℂ))
def meter (L H : ℕ) (t : Twist) := U L H t * diag L H t * (U L H t)ᴴ
def density (L H : ℕ) (t : Twist) := meter L H t * Bose.plane L H t

theorem meter_symm (L H : ℕ) (t : Twist) : (meter L H t)ᴴ = meter L H t := by
  simp only [meter,diag,conjTranspose_mul,conjTranspose_conjTranspose,
    diagonal_conjTranspose,Matrix.mul_assoc]
  rw [show star (fun i : Index L H => (level t i:ℂ)) = (fun i => (level t i:ℂ)) by
    ext i; simp]

theorem diag_blocks (L H : ℕ) (t : Twist) :
    diag L H t * blocks (fibre t band) = blocks (fibre t band) * diag L H t := by
  apply Matrix.ext
  rintro ⟨i,a⟩ ⟨j,b⟩
  simp only [diag,diagonal_mul,mul_diagonal,blocks,Matrix.of_apply]
  split
  · subst j; rw [level,level,mul_comm]
  · rw [mul_zero,zero_mul]

variable [NeZero L] [NeZero H]

theorem density_rev (t : Twist) : density L H t = Bose.plane L H t * meter L H t := by
  simp only [density,meter,Bose.plane,Box.fold,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (U L H t)ᴴ,← Matrix.mul_assoc (U L H t)ᴴ (U L H t),unitary',
    Matrix.one_mul,Matrix.one_mul,← Matrix.mul_assoc (diag L H t),diag_blocks,Matrix.mul_assoc]

theorem density_symm (t : Twist) : (density L H t)ᴴ = density L H t := by
  rw [density,conjTranspose_mul,(plane_proj t).symm,meter_symm,← density_rev]
  rfl

theorem density_lower (t : Twist) : density L H t * Bose.plane L H t = density L H t := by
  rw [density,Matrix.mul_assoc,(plane_proj t).idem]

theorem lower_density (t : Twist) : Bose.plane L H t * density L H t = density L H t := by
  rw [density_rev,← Matrix.mul_assoc,(plane_proj t).idem]

theorem read_lower (t : Twist) (z : ℂ) :
    read L H t z ᵥ* Bose.plane L H t = read L H t z := by
  funext i
  have he := (assay_sheet t i).interpolate.1
  have hx (j : Index L H) : values L H (Bose.assay t i) j = Bose.plane L H t j i := by
    rw [values,assay_sample,mul_div_cancel_left₀ _ (scalar_ne _ _)]
  simpa only [synth,hx,read,vecMul,dotProduct] using congrFun he z

theorem read_packet (t : Twist) (z : ℂ) (i : Index L H) :
    (contactScale:ℂ) * (read L H t z ᵥ* U L H t) i =
      (Bose.shrink t i:ℂ) * Bose.basisRow t i z := by
  let f := fun j : Index L H => (Bose.shrink t j:ℂ) * Bose.basisRow t j z
  have he : (contactScale:ℂ) • read L H t z = f ᵥ* (U L H t)ᴴ := by
    funext j
    exact Bose.row_decomp t j z
  have hx := congrArg (fun v => (v ᵥ* U L H t) i) he
  simpa only [smul_vecMul,Pi.smul_apply,smul_eq_mul,vecMul_vecMul,unitary',vecMul_one] using hx

omit [NeZero L] [NeZero H] in
theorem level_balance (t : Twist) (i : Index L H) :
    (level t i:ℂ) * (Bose.shrink t i:ℂ)^2 = 2 * (contactScale:ℂ)^2 := by
  have hp := denominator (momentum t i.1).1 (momentum t i.1).2
  suffices level t i * (Bose.shrink t i)^2 = 2*contactScale^2 by exact_mod_cast this
  rw [level,Bose.shrink,Bose.damping,Bose.radius,div_pow,Real.sq_sqrt (by norm_num),
    Real.sq_sqrt (by positivity),contactScale,Real.sq_sqrt (by norm_num)]
  field_simp

theorem read_density (t : Twist) (z w : ℂ) :
    read L H t z ᵥ* density L H t ⬝ᵥ star (read L H t w) = target L H t z w := by
  rw [density_rev,← vecMul_vecMul,read_lower,meter,← vecMul_vecMul,← vecMul_vecMul,
    ← dotProduct_mulVec,← star_vecMul,dotProduct,target,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [diag,vecMul_diagonal,Pi.star_apply,Complex.star_def]
  have hw := congrArg (starRingEnd ℂ) (read_packet t w i)
  simp only [map_mul,Complex.conj_ofReal] at hw
  apply mul_left_cancel₀ (pow_ne_zero 2 contact_ne)
  calc
    _ = (level t i:ℂ) * ((contactScale:ℂ)*(read L H t z ᵥ* U L H t) i) *
        ((contactScale:ℂ)*conj ((read L H t w ᵥ* U L H t) i)) := by ring
    _ = _ := by
      rw [read_packet,hw]
      linear_combination Bose.basisRow t i z * conj (Bose.basisRow t i w) * level_balance t i

end FCI.Bose.Canonical.Arc
