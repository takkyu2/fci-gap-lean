module

public import FCI.Bose.Probe

/-!
# Exact multipliers at an arbitrary winding and after pair removal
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

theorem assay_turn (θ : Twist) (p : Orb (Cell L H)) (s : Site) (z : ℂ) :
    assay θ p (z+Z (turn (2*L) H s)) = seam θ L H s z * assay θ p z := by
  rw [← pos_turn]
  simp only [assay,translate_periodize,seam_common,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem probe_turn (θ : Twist) (ψ : Space L H) (s : Site) (z : ℂ) :
    probe L H θ (z+Z (turn (2*L) H s)) ψ = seam θ L H s z • probe L H θ z ψ := by
  simp only [probe,row_apply,assay_turn,smul_sum,mul_smul]

theorem pair_turn (θ : Twist) (ψ : Space L H) (s : Site) (z : ℂ) :
    diagonalPair θ ψ (z+Z (turn (2*L) H s)) =
      seam θ L H s z ^ 2 • diagonalPair θ ψ z := by
  simp only [diagonalPair,probe_turn,map_smul,sq,mul_smul]

theorem pair_covariant (θ : Twist) (ψ : Space L H) :
    CovariantNorm (2*L) H 1 (diagonalPair θ ψ) := by
  intro z s
  rw [pair_turn,norm_smul,norm_pow,seam_norm,← mul_assoc,sq (exp _),
    ← exp_add,← exp_add]
  congr 2
  ring

theorem probe_at (h : Low (plane L H θ) ψ) (p : Orb (Cell L H)) (j : Site) :
    probe L H θ (tile p+Z (turn (2*L) H j)) ψ =
      (seam θ L H j (tile p)*scalar (loc p.1) p.2) • Bose.lower p ψ := by
  rw [probe_turn,probe_sample h,mul_smul]

theorem pair_at (h : Low (plane L H θ) ψ) (p : Orb (Cell L H)) (j : Site) :
    diagonalPair θ ψ (tile p+Z (turn (2*L) H j)) = 0 := by
  rw [diagonalPair,probe_at h,map_smul,probe_at (h.removal p),lower_sq,smul_zero,smul_zero]

theorem removed_deriv (h : Low (plane L H θ) ψ) (p : Orb (Cell L H)) (j : Site) :
    Bose.lower p (deriv (diagonalPair θ ψ) (tile p+Z (turn (2*L) H j))) = 0 := by
  rw [(diagonal_deriv ..).deriv,probe_at h,map_smul,map_smul,map_smul,probeFirst,
    ← row_lower,lower_sq,map_zero,smul_zero,smul_zero]

end FCI.Bose
