module

public import FCI.Bose.Loss.Insert

/-!
# Attenuation of a row and of its square, with no dependence on particle number
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Loss
open Canonical Cap Hol
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : ℕ}
    {i j : ι} {v w : Ket ι K} {s u : Config ι K} {S T : Finset ι}
    {d e : ℤ} {A B : Act ι K} {a b : ℝ}
variable {f g : ι → ℝ}

def damp (f : ι → ℝ) (b : ι → ℂ) := fun i => (f i : ℂ) * b i

def Covers (S : Finset ι) (f : ι → ℝ) := ∀ i, i ∉ S → f i = 1

omit [Fintype ι] in
theorem Covers.scale_eq (hf : Covers S f) (i : ι) : scale S f i = f i := by
  by_cases he : i ∈ S
  · rw [scale,ite_eq_left he]
  rw [scale,ite_eq_right he,hf i he,Complex.ofReal_one]

theorem Bank.mode_pass (p : Bank K S f) (hf : Covers S f) (u : p.I) (b : ι → ℂ) (v : Ket ι K) :
    mode K b (p.op u v) = p.op u (mode K (damp f b) v) := by
  simp only [mode_apply,p.pass,hf.scale_eq,map_sum,map_smul,damp,smul_smul,mul_comm]

theorem Bank.pair_pass (p : Bank K S f) (hf : Covers S f) (u : p.I) (b : ι → ℂ) (v : Ket ι K) :
    pair K b (p.op u v) = p.op u (pair K (damp f b) v) := by
  rw [pair_apply,p.mode_pass hf,p.mode_pass hf,pair_apply,map_smul]

theorem Bank.mode_total (p : Bank K S f) (hf : Covers S f) (b : ι → ℂ) (v : Ket ι K) :
    (∑ u, ‖mode K b (p.op u v)‖^2) = ‖mode K (damp f b) v‖^2 := by
  simp only [p.mode_pass hf,p.law]

theorem Bank.pair_total (p : Bank K S f) (hf : Covers S f) (b : ι → ℂ) (v : Ket ι K) :
    (∑ u, ‖pair K b (p.op u v)‖^2) = ‖pair K (damp f b) v‖^2 := by
  simp only [p.pair_pass hf,p.law]

omit [DecidableEq ι] in
theorem damp_bound (hf : ∀ i, f i ∈ Set.Icc (0:ℝ) 1) (b : ι → ℂ) :
    (∑ i, ‖damp f b i‖) ≤ ∑ i, ‖b i‖ := by
  refine sum_le_sum fun i _ => ?_
  rw [damp,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hf i).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (hf i).2

omit [Fintype ι] [DecidableEq ι] in
theorem damp_diff (f g : ι → ℝ) (b : ι → ℂ) (i : ι) :
    ‖damp f b i - damp g b i‖ = |f i-g i| * ‖b i‖ := by
  rw [damp,damp,← sub_mul,←Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]

end FCI.Bose.Loss
