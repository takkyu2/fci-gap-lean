module

public import FCI.Bose.Canonical.NoDouble
public import FCI.Bose.Canonical.Intertwine
public import FCI.Bose.Zero

/-!
# Compression of the auxiliary form to the two physical spins per cell
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Twist} {x y z u : ℂ}
variable {v : Full L H K}
open JetSeries Radial
variable {ψ φ : Space L H}

def spinHit (L H : ℕ) (t : Twist) (x : ℂ) : Module.End ℂ (Space L H) :=
  let a := Bose.row (probe L H t x)
  (coeff:ℂ) • (a.comp a)

def spinContact (t : Twist) (ψ : Space L H) :=
  weight * ∫ x in dom L H, ‖spinHit L H t x ψ‖^2

def spinHigh (t : Twist) (ψ : Space L H) := Fock.energy (hop (upper L H t)) ψ

def spinCost (t : Twist) (ψ : Space L H) := spinContact t ψ + spinHigh t ψ

theorem spinHit_eq (K : ℕ) (t : Twist) (ψ : Space L H) (x : ℂ) :
    removed t (includeSpin K ψ) x = includeSpin K (spinHit L H t x ψ) :=
  pair_spin K ψ _

theorem spinContact_eq (K : ℕ) (t : Twist) (ψ : Space L H) :
    contact t (includeSpin K ψ) = spinContact t ψ := by
  simp only [contact,spinHit_eq,spin_norm,spinContact]

theorem spinHit_scale (t : Twist) (ψ : Space L H) (x : ℂ) :
    spinHit L H t x ψ =
      (coeff:ℂ) • ((envelopeAt (small x) * contactScale : ℂ)^2 • diagonalPair t ψ x) := by
  have he : Bose.row (probe L H t x) =
      (envelopeAt (small x) * contactScale : ℂ) • Bose.probe L H t x := by
    simp only [Bose.probe,Bose.row,probe,smul_sum,smul_smul,mul_assoc]
  simp only [spinHit,he,LinearMap.smul_apply,LinearMap.comp_apply,map_smul,smul_smul,
    diagonalPair,sq,mul_assoc]

theorem spinHit_zero : spinHit L H θ x ψ = 0 ↔ diagonalPair θ ψ x = 0 := by
  have hc : (coeff:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by unfold coeff; positivity)
  have he : (envelopeAt (small x) * contactScale : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (env_pos _).ne')
      (Complex.ofReal_ne_zero.mpr (by unfold contactScale; positivity))
  rw [spinHit_scale,smul_eq_zero,or_iff_right hc,smul_eq_zero,or_iff_right (pow_ne_zero _ he)]

variable [NeZero L] [NeZero H]

theorem spinHigh_eq (K : ℕ) (t : Twist) (ψ : Space L H) :
    countQ (upper L H t) (includeSpin K ψ) = spinHigh t ψ := by
  simp only [spinHigh,projector_count (upper_proj t),countQ,mode_spin,spin_norm]

theorem spinCost_eq (K : ℕ) (t : Twist) (ψ : Space L H) :
    cost t (includeSpin K ψ) = spinCost t ψ := by
  rw [cost,spinHigh_eq,spinContact_eq,spinCost]

theorem spinCost_zero :
    spinCost θ ψ = 0 ↔ Low (plane L H θ) ψ ∧ ∀ x, diagonalPair θ ψ x = 0 := by
  rw [← spinCost_eq 0,cost_zero]
  have he (φ : Space L H) : includeSpin 0 φ = 0 ↔ φ = 0 := (spin_inj 0).eq_iff' (map_zero _)
  simp only [Vacant,mode_spin,he,spinHit_eq,spinHit_zero,Low,upper]

end FCI.Bose.Canonical
