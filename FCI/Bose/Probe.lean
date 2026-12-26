module

public import FCI.Bose.Sites

/-!
# Commuting physical evaluation probes and their first derivatives
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose
open Fock

open _root_.FCI.Frame
variable {L H : ℕ} {x y : ℝ} {z w u : ℂ} {i j : Site} {α β : Fin 2}

open Matrix

open Box
variable {N n : ℕ} {θ : Twist} {ψ : Space L H} {p : Orb (Cell L H)}

def probe (L H : ℕ) (θ : Twist) (z : ℂ) := Bose.row (fun p : Orb (Cell L H) => assay θ p z)
def probeFirst (L H : ℕ) (θ : Twist) (z : ℂ) :=
  Bose.row (fun p : Orb (Cell L H) => deriv (assay θ p) z)

def diagonalPair (θ : Twist) (ψ : Space L H) (z : ℂ) :=
  probe L H θ z (probe L H θ z ψ)

theorem probe_deriv (L H : ℕ) (θ : Twist) (z : ℂ) :
    HasDerivAt (fun w => LinearMap.toContinuousLinearMap (probe L H θ w))
      (LinearMap.toContinuousLinearMap (probeFirst L H θ z)) z := by
  simp only [probe,probeFirst,Bose.row,map_sum,map_smul]
  refine HasDerivAt.fun_sum fun i _ => ?_
  exact ((assay_diff θ i) z).hasDerivAt.smul_const (LinearMap.toContinuousLinearMap (Bose.lower i))

theorem apply_probe (θ : Twist) (z : ℂ) {f : ℂ → Space L H} {v : Space L H}
    (hf : HasDerivAt f v z) :
    HasDerivAt (fun w => probe L H θ w (f w))
      (probeFirst L H θ z (f z) + probe L H θ z v) z :=
  (probe_deriv L H θ z).clm_apply hf

theorem probe_velocity (θ : Twist) (ψ : Space L H) (z : ℂ) :
    HasDerivAt (fun w => probe L H θ w ψ) (probeFirst L H θ z ψ) z := by
  simpa using! apply_probe θ z (hasDerivAt_const (𝕜 := ℂ) z ψ)

theorem diagonal_deriv (θ : Twist) (ψ : Space L H) (z : ℂ) :
    HasDerivAt (diagonalPair θ ψ)
      ((2:ℂ) • probeFirst L H θ z (probe L H θ z ψ)) z := by
  have h := apply_probe θ z (probe_velocity θ ψ z)
  rw [two_smul]
  rw [show probeFirst L H θ z (probe L H θ z ψ) =
    probe L H θ z (probeFirst L H θ z ψ) from row_comm ..] at h ⊢
  exact h

theorem diagonal_diff (θ : Twist) (ψ : Space L H) :
    Differentiable ℂ (diagonalPair θ ψ) :=
  fun z => (diagonal_deriv θ ψ z).differentiableAt

theorem probe_sample (h : Low (plane L H θ) ψ) (p : Orb (Cell L H)) :
    probe L H θ (tile p) ψ = scalar (loc p.1) p.2 • Bose.lower p ψ := by
  rw [probe,← h.project p]
  simp only [row_apply,assay_sample,smul_sum,mul_smul]

end FCI.Bose
