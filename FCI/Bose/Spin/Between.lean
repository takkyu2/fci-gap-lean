module

public import FCI.Bose.Spin.Far

/-!
# Seam suppression of the spin Hamiltonian between states at arbitrary twists
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Box Fock Cooling Screen
open Box.Mesh (Clear readout CrossTest)
variable {L H N n : ℕ} [NeZero L] [NeZero H] {t s : Twist} {x : Cell L H}
    {A B : EndC L H} {r C μ m R ε δ : ℝ}
    {i j : Orb (Cell L H)} {u v w : Space L H}

namespace Bounds
variable (p : Bounds)

def prefactor (L H : ℕ) := 4*(orbitals L H)^3*p.D*p.C

theorem prefactor_nn (L H : ℕ) : 0 ≤ p.prefactor L H := by
  have := p.nonneg
  have := p.nn
  have := orbitals_nn L H
  unfold prefactor
  positivity

theorem between (h : Low (plane L H t) u) (k : Dark s N v)
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (ha : ‖A‖ ≤ 1)
    (hb : Supported (sites (inside x R)) 0 B) (he : ‖A-B‖ ≤ ε)
    (hx : Clear x (R+m+m)) (hm : 0 ≤ m) (hd : exp (-p.r*m) ≤ ε) (μ : ℝ) :
    ‖⟪v,hard L H t μ N (A u)⟫_ℂ‖ ≤ p.prefactor L H*ε := by
  have hh := (exp_pos _).le.trans hd
  have hp := p.nn
  have hn := p.nonneg
  have ho := orbitals_nn L H
  have one (i : Orb (Cell L H)) :
      ‖⟪Bose.row ((1-plane L H t) i) v,Bose.row (kin L H t i) (A u)⟫_ℂ‖ ≤
        orbitals L H*(2*p.D) * (orbitals L H*(p.C*(2*ε))) := by
    refine (norm_inner_le_norm ..).trans ?_
    rcases le_or_gt (sep x i.1) (R+m) with hi|hi
    · have h₁ := upper_norm (i := i) (t := t) k.low hv (p.diff_le (hx.near hm hi) hm s t)
      have h₂ := mode_norm (p.kin_le t i) (u := A u) ((A.le_opNorm _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hu).trans ha))
      refine (mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity)).trans ?_
      have ht : exp (-p.r*m) ≤ 2*ε := by linarith
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2*p.D)) ho)
        (by positivity : 0 ≤ orbitals L H*p.C)).trans_eq (by ring)
    have h₁ := upper_norm (i := i) (s := s) (t := t) (C := 2*p.D) k.low hv
      (fun j => (norm_sub_le ..).trans (by rw [two_mul]; exact add_le_add (p.plane_le ..) (p.plane_le ..)))
    exact mul_le_mul h₁ (p.far_kin h hu ha hb he hi hd) (norm_nonneg _) (by positivity)
  rw [factor k.sector]
  refine (norm_sum_le ..).trans ((sum_le_sum (fun i _ => one i)).trans_eq ?_)
  rw [sum_const,card_univ,nsmul_eq_mul,prefactor,orbitals]
  ring

end Bounds

end FCI.Bose.Spin
