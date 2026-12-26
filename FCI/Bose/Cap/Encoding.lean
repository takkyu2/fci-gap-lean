module

public import FCI.Bose.Cap.Reduction

/-!
# One-particle rows and contact pairs as detector words
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Cap
open Canonical Hol
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K n : ℕ}
    {i j : ι} {v w : Ket ι K} {f : ι → ℂ}
variable {p q : Word ι} {s : Config ι K} {c : ℕ} {a : ℝ}
variable {X Y : Word ι → ℂ} {far : Bool}

def oneWord (f : ι → ℂ) : Word ι → ℂ := Sum.elim f (fun _ => 0)
def twoWord (f : ι → ℂ) : Word ι → ℂ :=
  Sum.elim (fun _ => 0) (fun p => (Canonical.coeff:ℂ) * (f p.1 * f p.2))

theorem detect_one (K : ℕ) (f : ι → ℂ) : detect K (oneWord f) = mode K f := by
  simp [detect,oneWord,Fintype.sum_sum_type,lowerWord,mode]

theorem detect_two (K : ℕ) (f : ι → ℂ) : detect K (twoWord f) = pair K f := by
  apply LinearMap.ext
  intro v
  simp [detect_apply,twoWord,Fintype.sum_sum_type,Fintype.sum_prod_type,
    lowerWord,pair_apply,mode_apply,smul_sum,smul_smul,down_down]

theorem detect_scale (K : ℕ) (X : Word ι → ℂ) (b : ℂ) :
    detect K (b • X) = b • detect K X := by
  simp only [detect,Pi.smul_apply,smul_eq_mul,smul_sum,smul_smul]

omit [DecidableEq ι] in
theorem size_scale (X : Word ι → ℂ) (b : ℂ) : size (b • X) = ‖b‖*size X := by
  simp only [size,Pi.smul_apply,norm_smul,mul_sum]

theorem load_scale (X : Word ι → ℂ) (b : ℂ) (i : ι) :
    loadAt (b • X) i = ‖b‖*loadAt X i := by
  simp only [loadAt,Pi.smul_apply,norm_smul,mul_sum,mul_assoc]

omit [DecidableEq ι] in
theorem size_one (f : ι → ℂ) : size (oneWord f) = ∑ i, ‖f i‖ := by
  simp [size,Fintype.sum_sum_type,oneWord]

theorem load_one (f : ι → ℂ) (i : ι) : loadAt (oneWord f) i = ‖f i‖ := by
  simp [loadAt,Fintype.sum_sum_type,oneWord,touches,legs]

end FCI.Bose.Cap
