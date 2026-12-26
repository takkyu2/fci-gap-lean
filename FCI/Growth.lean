module

public import FCI.Transport

/-!
# Exact growth of the one-, two- and three-particle rows
-/

@[expose] public section
noncomputable section
open Finset Real
open scoped ComplexConjugate
namespace FCI.Box
open _root_.FCI.Frame Fock Jets

variable {L H : ℕ} (θ : Twist) (ψ : State (Orb (Cell L H)))

def oneRow (z : ℂ) := modes L H θ z 0 ψ

theorem one_diff : Differentiable ℂ (oneRow θ ψ) :=
  fun z => (single (row_diff θ) 0 ψ z).differentiableAt

theorem one_deriv (z : ℂ) : deriv (oneRow θ ψ) z = modes L H θ z 1 ψ :=
  (single (row_diff θ) 0 ψ z).deriv

theorem shift_pair (j : Site) (z : ℂ) :
    Jets.pair (row θ) ψ (z+Z (turn L H j)) =
    twistFactor θ L H j z ^ 2 • Jets.pair (row θ) ψ z := by
  let A := modes L H θ z
  let B := modes L H θ (z+Z (turn L H j))
  change B 0 (B 1 ψ) = _ • A 0 (A 1 ψ)
  have he : A 0 (A 0 ψ) = 0 := mode_self _ _
  unfold A at he
  unfold B A
  rw [shift_zero, shift_one, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.add_apply, LinearMap.smul_apply, map_smul, map_add, map_smul, he,
    smul_zero, add_zero, sq, mul_smul]

theorem shift_triple (j : Site) (z : ℂ) :
    triple (row θ) ψ (z+Z (turn L H j)) =
    twistFactor θ L H j z ^ 3 • triple (row θ) ψ z := by
  let A := modes L H θ z
  let B := modes L H θ (z+Z (turn L H j))
  change B 0 (B 1 (B 2 ψ)) = _ • A 0 (A 1 (A 2 ψ))
  have ha : Anti A := anti _ _
  have h0 : A 0 (A 1 (A 0 ψ)) = 0 := by rw [ha 0 1, square ha, map_zero, neg_zero]
  have he (i : ℕ) (v : State (Orb (Cell L H))) : A i (A i v) = 0 := square ha i v
  unfold A at h0 he
  unfold B A
  rw [shift_zero, shift_one, shift_two]
  simp only [LinearMap.smul_apply, LinearMap.add_apply, map_add, map_smul, he, map_zero, h0,
    smul_zero, add_zero, pow_succ, pow_zero, one_mul, mul_smul]

theorem covariant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} (θ : Twist) (p : ℕ)
    (h : ∀ j z, f (z+Z (turn L H j)) = twistFactor θ L H j z ^ p • f z) :
    CovariantNorm L H p f := by
  intro z j
  rw [h, norm_smul, norm_pow, twist_norm, ← exp_nat_mul, ← mul_assoc, ← Real.exp_add]
  congr 2
  ring

variable [NeZero L] [NeZero H]

theorem growth_one : Growth 1 (oneRow θ ψ) := by
  apply growth_of_periods (L := L) (H := H) (one_diff θ ψ).continuous
  simpa using (covariant (L := L) (H := H) (f := oneRow θ ψ) θ 1 (by
    intro j z
    rw [oneRow, shift_zero, LinearMap.smul_apply, pow_one, oneRow]))

theorem growth_pair : Growth 2 (Jets.pair (row θ) ψ) := by
  apply growth_of_periods (L := L) (H := H) (pair_diff (row_diff θ) ψ).continuous
  simpa using covariant θ 2 (shift_pair θ ψ)

theorem growth_triple : Growth 3 (triple (row θ) ψ) := by
  apply growth_of_periods (L := L) (H := H) (triple_diff (row_diff θ) ψ).continuous
  simpa using covariant θ 3 (shift_triple θ ψ)

end FCI.Box
