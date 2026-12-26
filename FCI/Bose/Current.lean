module

public import FCI.Bose.Moments

/-!
# Physical current regularity without a projection onto the lower band
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped ContDiff InnerProductSpace ComplexConjugate
namespace FCI.Bose
open Fock
open _root_.FCI.Frame Box

open Berry Matrix

theorem normalizer_smooth : ContDiff ℝ ∞ (fun t : Twist => (normalizer t.1 t.2:ℂ)) := by
  simp only [normalizer,Matrix.trace_fin_two]
  exact Complex.ofRealCLM.contDiff.comp
    (Complex.reCLM.contDiff.comp ((gram_smooth 0 0).add (gram_smooth 1 1)))

theorem band_smooth : Smooth (fun t => band t.1 t.2) := by
  intro i j
  simp only [band,Matrix.smul_apply,smul_eq_mul]
  exact (normalizer_smooth.inv fun _ => Complex.ofReal_ne_zero.mpr (denominator _ _).ne').mul
    (gram_smooth i j)

theorem kinetic_smooth : Smooth (fun t => kinetic t.1 t.2) := by
  intro i j
  simp only [kinetic,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply]
  apply ContDiff.mul _ (contDiff_const.sub (band_smooth i j))
  exact Complex.ofRealCLM.contDiff.comp (f := fun t : Twist => spread t.1 t.2)
    (by unfold spread; fun_prop)

theorem kin_smooth (L H : ℕ) : Smooth (kin L H) := fold_smooth _ _ kinetic_smooth

variable {L H : ℕ}

theorem spin_smooth {A : Twist → Hopping (Cell L H)} (ha : Smooth A) (μ : ℝ) (N : ℕ) :
    Smooth (fun t => matrixOf (spinHamiltonian (A t) μ N)) := by
  intro i j
  simp only [spinHamiltonian,hop,matrixOf,map_sub,map_sum,map_smul,
    Matrix.sub_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  apply ContDiff.sub _ contDiff_const
  exact ContDiff.sum fun x _ => ContDiff.sum fun y _ => (ha x y).mul contDiff_const

theorem hard_smooth (L H : ℕ) (μ : ℝ) (N : ℕ) :
    Smooth (fun t => matrixOf (hard L H t μ N)) :=
  spin_smooth (kin_smooth L H) μ N

end FCI.Bose
