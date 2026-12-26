module

public import FCI.Bose.Cert.Supported
public import FCI.Bose.Cert.Diagonal

/-!
# The four-body allowance on the actual contact image, in real units
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.EvenCert
open FCI.Cert

open Hol

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {d : ℕ} {w : ℕ → E} {ρ : ℝ}

def base (ρ : ℝ) (w : ℕ → E) (h g : ℕ) := ρ * ip (w h) (w g)

def matrixCost (d : ℕ) (G : ℕ → ℕ → ℝ) := ∑ h ∈ range (dim d), ∑ g ∈ range (dim d),
  fourScale d * (scaledC rows d h g:ℝ) * normGram d h g G

theorem cost_tax (hρ : 0 ≤ ρ) (hu : d ≤ 17) (hs : Supported d w) :
    matrixCost d (base ρ w) ≤ 1/40000 * (∑ h ∈ range (dim d), mass d h (base ρ w))
      + 4/5 * mass d 0 (base ρ w) := by
  have h := support_form hu hs
  have ha : 0 ≤ ∑ i ∈ range (dim d), ∑ j ∈ range (dim d),
      rawScale d * (four rows d i j:ℝ) * base ρ w i j := by
    refine (mul_nonneg (mul_nonneg (rawScale_pos d).le hρ) h).trans_eq ?_
    simp only [mul_sum,base]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  apply sub_nonneg.mp
  refine ha.trans_eq ?_
  trans ∑ i ∈ range (dim d), (tax i * mass d i (base ρ w) - ∑ j ∈ range (dim d),
    fourScale d * (scaledC rows d i j:ℝ) * normGram d i j (base ρ w))
  · refine sum_congr rfl fun i hi => ?_
    refine (sum_congr rfl fun j hj => raw_entry hi hj _).trans ?_
    rw [sum_sub_distrib,sum_ite_eq,ite_eq_left hi]
  have h₀ : 0 ∈ range (dim d) := by rw [mem_range,dim]; omega
  simp only [tax_eq,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq',
    ite_eq_left h₀,matrixCost,mul_sum,sum_sub_distrib]

end FCI.EvenCert
