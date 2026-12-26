module

public import FCI.OddColumns

/-!
# Relative polynomial of the four annihilators
-/

@[expose] public section
noncomputable section
open Finset Real
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open Hol
open Cert (Index₂ orders dim u rot jointFact splitFact)

variable {L H : ℕ} (t : Deformation) (v : Space L H)

theorem fFour_tay (a b : ℝ) (d : ℕ) :
    tay (fFour t v a b) d =
      ∑ r ∈ range (d+1), ((b^r*a^(d-r):ℝ):ℂ) • relColumn t v d r := by
  rw [fFour,fourVec_tay]
  simp only [relColumn,slaterColumn,smul_sum,← mul_smul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_smul]
  congr 1
  have he := congrArg Complex.ofReal (Cert.center_expansion hi a b)
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_sub,
    Complex.ofReal_ofNat,mul_assoc] at he ⊢
  exact he

theorem fFour_odd (a b : ℝ) (d : ℕ) :
    tay (fFour t v a b) d =
      ∑ h ∈ range (dim d), ((b^(2*h+1)*a^(d-(2*h+1)):ℝ):ℂ) • relColumn t v d (2*h+1) := by
  rw [fFour_tay,Cert.odd_sum d _ (fun r _ hr => by rw [relColumn_even t v hr,smul_zero])]

def rayColumn (T : ℕ) (x y : ℝ) :=
  ∑ i ∈ orders T, ((x^i.1 * y^i.2:ℝ):ℂ) • fourColumn t v T i

theorem rayColumn_eq (T : ℕ) (x y : ℝ) :
    rayColumn t v T x y = tay (fourVec t v x y 1) T := by
  simp only [rayColumn,fourVec_tay,one_pow,mul_one,Complex.ofReal_pow,Complex.ofReal_mul]

theorem rayColumn_inner [NeZero L] [NeZero H] (T : ℕ) (x y a b : ℝ) :
    ip (rayColumn t v T x y) (rayColumn t v T a b) =
      ∑ d ∈ range (T+1), ((x+(y+1))*(a+(b+1))/4)^(T-d) / (T-d).factorial *
        ip (tay (fFour t v (x-(y+1):ℝ) (y-1:ℝ)) d)
          (tay (fFour t v (a-(b+1):ℝ) (b-1:ℝ)) d) := by
  rw [rayColumn_eq,rayColumn_eq]
  apply ip_diag (fourVec_diff t v _ _ _) (fourVec_diff t v _ _ _) (fFour_diff t v _ _)
    (fFour_diff t v _ _)
  intro z w
  rw [fourVec_inner]
  simp only [map_add,Complex.conj_ofReal,map_one]
  push_cast
  rfl

end FCI.Box
