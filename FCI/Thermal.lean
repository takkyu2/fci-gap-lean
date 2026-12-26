module

public import FCI.SignalSelection

/-!
# A partition sum for the dimension estimate

All traces are explicit sums of real numbers in orthonormal bases.
The real parameter in this argument is a counting device.
-/

@[expose] public section
noncomputable section
open Finset Module Real
open scoped InnerProductSpace
namespace FCI.Signal
open Cooling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {A B C : Obs E}

abbrev Symmetric (A : Obs E) := A.toLinearMap.IsSymmetric

abbrev Labels (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :=
  Fin (finrank ℂ E)

def basis (h : Symmetric A) : OrthonormalBasis (Labels E) ℂ E :=
  h.eigenvectorBasis rfl

def level (h : Symmetric A) (i : Labels E) : ℝ := h.eigenvalues rfl i

theorem eigen (h : Symmetric A) (i : Labels E) :
    A (basis h i) = (level h i : ℂ) • basis h i :=
  h.apply_eigenvectorBasis rfl i

def part (h : Symmetric A) : ℝ := ∑ i, exp (level h i)

def price (h : Symmetric A) (B : Obs E) : ℝ :=
  ∑ i, exp (level h i) * Cooling.val B (basis h i)

theorem expansion (h : Symmetric A) (v : E) :
    Cooling.val A v = ∑ i, level h i * ‖(basis h).repr v i‖^2 :=
  Level.expansion h rfl v

theorem weights (h : Symmetric A) (v : E) :
    ∑ i, ‖(basis h).repr v i‖^2 = ‖v‖^2 := by
  rw [← PiLp.norm_sq_eq_of_L2,LinearIsometryEquiv.norm_map]

theorem part_lower (h : Symmetric A) {v : E} (hn : ‖v‖ = 1) :
    exp (Cooling.val A v) ≤ part h := by
  have hh := weights h v
  rw [hn,one_pow] at hh
  have he : ∃ i, Cooling.val A v ≤ level h i := by
    by_contra! hk
    obtain ⟨i,hi,hi'⟩ := exists_ne_zero_of_sum_ne_zero
      (show (∑ i, ‖(basis h).repr v i‖^2) ≠ 0 by rw [hh]; norm_num)
    have hu : ∑ i, level h i * ‖(basis h).repr v i‖^2 <
        ∑ i, Cooling.val A v * ‖(basis h).repr v i‖^2 :=
      sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_right (hk j).le (sq_nonneg _))
        ⟨i,hi,mul_lt_mul_of_pos_right (hk i) ((sq_nonneg _).lt_of_ne hi'.symm)⟩
    rw [← expansion h,← mul_sum,hh,mul_one] at hu
    exact (lt_irrefl _ hu)
  obtain ⟨i,hi⟩ := he
  exact (exp_le_exp.mpr hi).trans (single_le_sum (f := fun j => exp (level h j))
    (fun _ _ => (exp_pos _).le) (mem_univ i))

theorem price_one (h : Symmetric A) : price h 1 = part h := by
  simp only [price,val_one,(basis h).orthonormal.1,one_pow,mul_one,part]

theorem part_zero (h : Symmetric (0:Obs E)) : part h = finrank ℂ E := by
  have he (i : Labels E) : level h i = 0 := by
    have hz := eigen h i
    rw [zero_apply,eq_comm,smul_eq_zero] at hz
    exact Complex.ofReal_eq_zero.mp (hz.resolve_right ((basis h).orthonormal.ne_zero i))
  simp [part,he,Labels]

end FCI.Signal
