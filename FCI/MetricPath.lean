module

public import FCI.MetricLine

/-!
# Affine interpolation of the one-particle evaluations
-/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open Fock _root_.FCI.Frame Jets Harmonic

variable {L H : ℕ}

namespace MetricPath

def edge (θ : Twist) : Bool → Deformation
  | false => original θ
  | true => isometryData θ

def basis (s : ℝ) : Bool → ℂ
  | false => 1-s
  | true => s

def slope : Bool → ℂ
  | false => -1
  | true => 1

theorem basis_deriv (s : ℝ) (i : Bool) :
    HasDerivAt (fun u : ℝ => basis u i) (slope i) s := by
  cases i
  · simpa [basis,slope] using! (Complex.ofRealCLM.hasDerivAt (x := s)).const_sub 1
  · simpa [basis,slope] using! (Complex.ofRealCLM.hasDerivAt (x := s))

theorem basis_norm {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (i : Bool) :
    ‖basis s i‖ ≤ 1 := by
  cases i
  · rw [basis,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_le]
    constructor <;> linarith [hs.1,hs.2]
  · rw [basis,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs.1]
    exact hs.2

def mix (s : ℝ) (k : Twist) := (1-s)*damping k + s

theorem within {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (k : Twist) :
    912/1000 ≤ mix s k ^ 2 ∧ mix s k ^ 2 ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := damping_sq k
  have hp := damping_pos k
  have hu : damping k ≤ 1 := by nlinarith
  unfold mix
  exact ⟨h₁.trans (pow_le_pow_left₀ hp.le
    (by nlinarith only [mul_nonneg hs.1 (sub_nonneg.mpr hu)]) 2),
    (pow_le_pow_left₀ (add_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) hp.le) hs.1)
      (by nlinarith only [mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr hu)] :
        (1-s)*damping k+s ≤ 1) 2).trans (by norm_num)⟩

def path (θ : Twist) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) : Deformation :=
  ⟨θ, some ⟨mix s,within hs⟩⟩

variable (θ : Twist) (x : Cell L H) (p : Index L H) {s : ℝ}

theorem local_eq (hs : s ∈ Set.Icc (0:ℝ) 1) (w : ℂ) :
    mLocal (path θ hs) x p w =
      ∑ i : Bool, basis s i * mLocal (edge θ i) x p w := by
  rw [Fintype.sum_bool]
  simp only [mLocal,entry,mShape,edge,basis,multiplierValue,path,original,isometryData,
    mix,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one,
    mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  ring

end MetricPath
end FCI.Box
