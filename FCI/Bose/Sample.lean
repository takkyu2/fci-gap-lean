module

public import FCI.Bose.Parent
public import FCI.Transport

/-!
# Sampling the analytical row at the two physical sites of every cell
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

def tile (p : Orb (Cell L H)) := subsite p.2 + pos (loc p.1)

def scalar (s : Site) (α : Fin 2) :=
  (parity s:ℂ) * Complex.exp ((conj (pos s)*subsite α + ((‖pos s‖^2:ℝ):ℂ)/2)/2) /
    weightAt α

theorem scalar_ne (s : Site) (α : Fin 2) : scalar s α ≠ 0 := by
  rw [scalar,parity_pow,weightAt,gaussian]
  exact div_ne_zero (mul_ne_zero (zpow_ne_zero _ (by norm_num)) (Complex.exp_ne_zero _))
    (div_ne_zero (Complex.exp_ne_zero _) two_ne_zero)

def assay (θ : Twist) (p : Orb (Cell L H)) (z : ℂ) :=
  (scale L H:ℂ)^2 * ∑ k : Cell L H,
    chi θ k (loc p.1) * (normalizer (freq θ.1 k.1) (freq θ.2 k.2):ℂ)⁻¹ *
      periodize p.2 (freq θ.1 k.1) (freq θ.2 k.2) z

theorem assay_diff (θ : Twist) (p : Orb (Cell L H)) : Differentiable ℂ (assay θ p) := by
  unfold assay
  apply Differentiable.const_mul
  apply Differentiable.fun_sum
  intro k _
  exact (periodize_diff _ _ _).const_mul _

theorem assay_sample (θ : Twist) (u v : Orb (Cell L H)) :
    assay θ v (tile u) = scalar (loc u.1) u.2 * plane L H θ u v := by
  obtain ⟨x,i⟩ := u
  obtain ⟨y,j⟩ := v
  rw [plane,fold_entry,assay,scalar]
  simp only [tile,translate_periodize,multiplier,chi_phase,chi_add,fibre,band,
    Matrix.smul_apply,smul_eq_mul,gram_apply]
  have hw : weightAt i ≠ 0 := div_ne_zero (Complex.exp_ne_zero _) two_ne_zero
  simp only [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  field_simp

end FCI.Bose
