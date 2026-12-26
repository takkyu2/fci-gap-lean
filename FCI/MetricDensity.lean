module

public import FCI.Deformation

/-!
# Periodicity for arbitrary admissible multipliers
-/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open Fock _root_.FCI.Frame Jets

variable {L H : ℕ}

theorem m_first (θ : Deformation) (p : Orb (Cell L H)) (j : Site) (w : ℂ) :
    deriv (mRow θ p) (w+Z (turn L H j)) = twistFactor θ L H j w *
      (deriv (mRow θ p) w + conj (Z (turn L H j))*mRow θ p w) := by
  have hd := ((mRow_diff θ p) (w+Z (turn L H j))).hasDerivAt.comp w
    ((hasDerivAt_id' w).add_const (Z (turn L H j)))
  have h := (twist_deriv θ L H j w).mul ((mRow_diff θ p) w).hasDerivAt
  simp only [Function.comp_def, m_period, mul_one] at hd
  rw [hd.unique h]
  ring

def mModes (L H : ℕ) (θ : Deformation) (w : ℂ) : ℕ → Op (Orb (Cell L H)) := jets (mRow θ) w

theorem m_zero (L H : ℕ) (θ : Deformation) (j : Site) (w : ℂ) :
    mModes L H θ (w+Z (turn L H j)) 0 =
      twistFactor θ L H j w • mModes L H θ w 0 := by
  simp only [mModes, jets, iteratedDeriv_zero, m_period, mode, smul_sum, mul_smul]

theorem m_one (L H : ℕ) (θ : Deformation) (j : Site) (w : ℂ) :
    mModes L H θ (w+Z (turn L H j)) 1 = twistFactor θ L H j w •
      (mModes L H θ w 1 + conj (Z (turn L H j)) • mModes L H θ w 0) := by
  simp only [mModes, jets, iteratedDeriv_zero, iteratedDeriv_one, m_first, mode,
    smul_sum, mul_smul, add_smul, sum_add_distrib, smul_add]

section
variable (θ : Deformation) (ψ : State (Orb (Cell L H)))

theorem m_pair (j : Site) (z : ℂ) :
    Jets.pair (mRow θ) ψ (z+Z (turn L H j)) =
    twistFactor θ L H j z ^ 2 • Jets.pair (mRow θ) ψ z := by
  let A := mModes L H θ z
  let B := mModes L H θ (z+Z (turn L H j))
  change B 0 (B 1 ψ) = _ • A 0 (A 1 ψ)
  have he : A 0 (A 0 ψ) = 0 := mode_self _ _
  unfold A at he
  unfold B A
  rw [m_zero, m_one, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.add_apply, LinearMap.smul_apply, map_smul, map_add, map_smul, he,
    smul_zero, add_zero, sq, mul_smul]

end

def mDensity (θ : Deformation) (ψ : State (Orb (Cell L H))) (z : ℂ) : ℝ :=
  exp (-2*‖z‖^2) * ‖Jets.pair (mRow θ) ψ z‖^2

def mContact (θ : Deformation) (ψ : State (Orb (Cell L H))) : ℝ :=
  2 / π * ∫ z in tile L H 0, mDensity θ ψ z

theorem mDensity_continuous (θ : Deformation) (ψ : State (Orb (Cell L H))) :
    Continuous (mDensity θ ψ) := by
  have hh := (pair_diff (mRow_diff θ) ψ).continuous
  unfold mDensity
  fun_prop

theorem mDensity_nonneg (θ : Deformation) (ψ : State (Orb (Cell L H))) : 0 ≤ mDensity θ ψ :=
  fun _ => mul_nonneg (exp_pos _).le (sq_nonneg _)

theorem mDensity_periodic (θ : Deformation) (ψ : State (Orb (Cell L H))) (z : ℂ) (j : Site) :
    mDensity θ ψ (z+Z (turn L H j)) = mDensity θ ψ z := by
  rw [mDensity, mDensity, m_pair, norm_smul, norm_pow, twist_norm, mul_pow,
    ← exp_nat_mul, ← exp_nat_mul, ← mul_assoc, ← Real.exp_add]
  congr 2
  push_cast
  ring

theorem mDensity_integrable (θ : Deformation) (ψ : State (Orb (Cell L H))) :
    IntegrableOn (mDensity θ ψ) (tile L H 0) :=
  ContinuousOn.integrableOn_compact (compact_tile ..) (mDensity_continuous θ ψ).continuousOn

theorem mContact_nonneg (θ : Deformation) (ψ : State (Orb (Cell L H))) :
    0 ≤ mContact θ ψ :=
  mul_nonneg (by positivity) (integral_nonneg (mDensity_nonneg θ ψ))

theorem mDensity_scale (θ : Deformation) (a : ℂ) (ψ : State (Orb (Cell L H))) (z : ℂ) :
    mDensity θ (a • ψ) z = ‖a‖^2 * mDensity θ ψ z := by
  simp only [mDensity, Jets.pair, w₂, map_smul, norm_smul, mul_pow]
  ring

end FCI.Box
