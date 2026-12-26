module

public import FCI.Bose.Canonical.Rows
public import FCI.RealPairing

/-!
# Occupations of a non-normalized mode controlled by its diagonal contact
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {K n : ℕ}
variable {v w : Ket ι K} {i j : ι} {s : Config ι K}

open Hol
variable {f g : ι → ℂ}

def Short (f : ι → ℂ) := ∑ i, ‖f i‖^2 ≤ 101/100

def density (K : ℕ) (f : ι → ℂ) := (LinearMap.adjoint (mode K f)).comp (mode K f)

def hit (f : ι → ℂ) (v : Ket ι K) := ‖mode K f (mode K f v)‖^2 / 2

theorem hit_nonneg (f : ι → ℂ) (v : Ket ι K) : 0 ≤ hit f v := by unfold hit; positivity

omit [Fintype ι] [DecidableEq ι] in
theorem ip_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (u w : E) :
    ip u w ≤ ‖u‖ * ‖w‖ :=
  (Complex.re_le_norm _).trans (norm_inner_le_norm ..)

omit [DecidableEq ι] in
theorem overlap_bound (hf : Short f) (hg : Short g) :
    ‖∑ i, f i * conj (g i)‖ ≤ 101/100 := by
  refine (norm_sum_le ..).trans ?_
  simp only [norm_mul,Complex.norm_conj]
  apply le_of_sq_le_sq _ (by norm_num)
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  rw [sq]
  exact mul_le_mul hf hg (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)

theorem density_ip (f : ι → ℂ) (v : Ket ι K) :
    ip (density K f v) v = ‖mode K f v‖^2 := by
  rw [ip,density,LinearMap.comp_apply,LinearMap.adjoint_inner_left]
  exact ip_self _

theorem density_pre (hf : Short f) (hv : Free (mode K f v)) :
    ‖density K f v‖^2 ≤ 2 * hit f v + 101/100 * ‖mode K f v‖^2 := by
  rw [density,LinearMap.comp_apply,mode_norm f hv,hit,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact add_le_add_right (mul_le_mul_of_nonneg_right hf (sq_nonneg _)) _

theorem occupation (hf : Short f) (hv : Free (mode K f v)) :
    ‖mode K f v‖^2 ≤ 21/20 * ‖v‖^2 + 2 * hit f v := by
  have h := ip_bound (density K f v) v
  rw [density_ip] at h
  linarith only [h,density_pre hf hv,sq_nonneg (‖density K f v‖ - 21/20 * ‖v‖),
    hit_nonneg f v,sq_nonneg ‖v‖]

theorem density_bound (hf : Short f) (hv : Free (mode K f v)) :
    ‖density K f v‖^2 ≤ 11/10 * ‖v‖^2 + 41/10 * hit f v := by
  linarith only [density_pre hf hv,occupation hf hv,hit_nonneg f v,sq_nonneg ‖v‖]

theorem overlap_split (f g : ι → ℂ) (hv : Free (mode K g v)) :
    ip (density K f v) (density K g v) = ‖mode K f (mode K g v)‖^2 +
      ip (mode K f v) ((∑ i, f i * conj (g i)) • mode K g v) := by
  rw [ip,density,density,LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.adjoint_inner_left,
    mode_adjoint f g hv,inner_add_right,LinearMap.adjoint_inner_right,mode_mode g f,
    Complex.add_re]
  exact congrArg (· + _) (ip_self _)

end FCI.Bose.Canonical
