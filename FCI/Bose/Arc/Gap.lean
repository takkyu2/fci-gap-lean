module

public import FCI.Bose.Arc.Kernel

/-!
# A volume-uniform spin gap on a two-layer coherent sampling path
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical.Arc

abbrev Double (L H : ℕ) := Fock.State (SiteId L H)

section
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Atlas L H} {x y z u : ℂ}
variable {v : Full L H K}
open JetSeries Radial
variable {ψ φ : Double L H}

def spinHit (L H : ℕ) (t : Atlas L H) (x : ℂ) : Module.End ℂ (Double L H) :=
  let a := Bose.row (probe L H t x)
  (coeff:ℂ) • (a.comp a)

def spinContact (t : Atlas L H) (ψ : Double L H) :=
  weight * ∫ x in dom L H, ‖spinHit L H t x ψ‖^2

def spinHigh (t : Atlas L H) (ψ : Double L H) := Fock.energy (hop (upper L H t)) ψ

def spinCost (t : Atlas L H) (ψ : Double L H) := spinContact t ψ + spinHigh t ψ

theorem spinHit_eq (K : ℕ) (t : Atlas L H) (ψ : Double L H) (x : ℂ) :
    removed t (includeSpin K ψ) x = includeSpin K (spinHit L H t x ψ) :=
  pair_spin K ψ _

theorem spinContact_eq (K : ℕ) (t : Atlas L H) (ψ : Double L H) :
    contact t (includeSpin K ψ) = spinContact t ψ := by
  simp only [contact,spinHit_eq,spin_norm,spinContact]

theorem spinHigh_eq (K : ℕ) (t : Atlas L H) (ψ : Double L H) :
    countQ (upper L H t) (includeSpin K ψ) = spinHigh t ψ := by
  simp only [spinHigh,projector_count (upper_proj t),countQ,mode_spin,spin_norm]

theorem spinCost_eq (K : ℕ) (t : Atlas L H) (ψ : Double L H) :
    cost t (includeSpin K ψ) = spinCost t ψ := by
  rw [cost,spinHigh_eq,spinContact_eq,spinCost]

variable [NeZero L] [NeZero H]

theorem spinCost_zero :
    spinCost θ ψ = 0 ↔ Low (plane L H θ) ψ ∧ ∀ x, spinHit L H θ x ψ = 0 := by
  rw [← spinCost_eq 0,cost_zero]
  have he (φ : Double L H) : includeSpin 0 φ = 0 ↔ φ = 0 := (spin_inj 0).eq_iff' (map_zero _)
  simp only [Vacant,mode_spin,he,spinHit_eq,Low,upper]
end

section
theorem uniform_compression :
    ∃ m₀ : ℕ, ∀ L H : ℕ, ∀ [NeZero L] [NeZero H], m₀ ≤ L → m₀ ≤ H →
      ∀ t : Atlas L H, ∀ ψ : Double L H, ∃ φ : Double L H, spinCost t φ = 0 ∧
        1/25 * ‖ψ-φ‖^2 ≤ spinCost t ψ := by
  obtain ⟨r,hr⟩ := near_kernel
  refine ⟨r,fun L H _ _ hl hh t ψ => ?_⟩
  let n := Fintype.card (SiteId L H)
  obtain ⟨w,hw,he⟩ := hr L H hl hh (n+2+2) n (by omega) t (includeSpin (n+2) ψ)
    ((spin_bound _ ψ).mono (Nat.le_add_right _ 2))
  obtain ⟨φ,hφ⟩ := spin_range w (no_double hw)
  rw [← hφ,spinCost_eq] at hw
  rw [← hφ,← map_sub,spin_norm,spinCost_eq] at he
  exact ⟨φ,hw,he⟩
end

end FCI.Bose.Canonical.Arc
