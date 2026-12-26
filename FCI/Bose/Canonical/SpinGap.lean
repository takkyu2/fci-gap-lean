module

public import FCI.Bose.Canonical.Compression
public import FCI.Bose.Penalty

/-!
# Uniform spin gap for the compressed contact parent in all dense sectors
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
open Fock (AtLeast Sector)
variable {N : ℕ}

theorem uniform_compression :
    ∃ m₀ : ℕ, ∀ L H : ℕ, ∀ [NeZero L] [NeZero H], m₀ ≤ L → m₀ ≤ H →
      ∀ t : Twist, ∀ ψ : Space L H, ∃ φ : Space L H, spinCost t φ = 0 ∧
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

variable [NeZero L] [NeZero H]

theorem dense_orthogonal (hm : L*H = 2*N) (hs : 3 ≤ N)
    (hn : AtLeast N ψ) (ho : ψ ∈ (Bose.ground L H θ N)ᗮ) (hf : spinCost θ φ = 0) :
    ⟪φ,ψ⟫_ℂ = 0 := by
  have he : Fock.mask (N ≤ ·) ψ = ψ := by
    apply PiLp.ext
    intro s
    by_cases hz : ψ s = 0
    · simp [Fock.mask_at,hz]
    · rw [Fock.mask_at,ite_eq_left (hn s hz)]
  have ha : AtLeast N (Fock.mask (N ≤ ·) φ) := by
    intro s h
    by_contra hl
    exact h (by rw [Fock.mask_at,ite_eq_right hl])
  have hg : Fock.mask (N ≤ ·) φ ∈ Bose.ground L H θ N := by
    rw [← Bose.penalty_zero hm hs,Bose.penalty,Fock.deficit_zero.mpr ha,add_zero,kinetic_zero,
      ← Bose.mask_hop,(Bose.kernel θ φ).mpr (spinCost_zero.mp hf).1,map_zero]
  have hz := ((Bose.ground L H θ N).mem_orthogonal ψ).mp ho _ hg
  rwa [Fock.mask_symm,he] at hz

theorem spin_gap :
    ∃ m₀ : ℕ, ∀ L H : ℕ, ∀ [NeZero L] [NeZero H], m₀ ≤ L → m₀ ≤ H →
      ∀ N : ℕ, L*H = 2*N → 3 ≤ N → ∀ t : Twist, ∀ ψ : Space L H, AtLeast N ψ →
        ψ ∈ (Bose.ground L H t N)ᗮ → 1/25 * ‖ψ‖^2 ≤ spinCost t ψ := by
  obtain ⟨r,hr⟩ := uniform_compression
  refine ⟨r,fun L H _ _ hl hh N hm hs t ψ hn ho => ?_⟩
  obtain ⟨φ,hφ,he⟩ := hr L H hl hh t ψ
  have hz := dense_orthogonal hm hs hn ho hφ
  have ht : ‖ψ‖^2 ≤ ‖ψ-φ‖^2 := by
    rw [norm_sub_rev,norm_sub_sq (𝕜:=ℂ),hz,map_zero,mul_zero,sub_zero]
    exact le_add_of_nonneg_left (sq_nonneg _)
  exact (mul_le_mul_of_nonneg_left ht (by norm_num)).trans he

end FCI.Bose.Canonical
