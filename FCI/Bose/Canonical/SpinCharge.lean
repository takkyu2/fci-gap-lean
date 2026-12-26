module

public import FCI.Bose.Canonical.BalanceFloor
public import FCI.DefectBound

/-!
# From the empty tilted contact to an extensive charge bound for physical spins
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
variable {w : Full L H K} {p : ℂ → ℝ} {s a b : ℝ} {N : ℕ}
open Screen
variable {hp : Mild p} {D : ℝ} {P : Envelope} {f : Cell L H → ℝ} {c : Cell L H}
variable [NeZero L] [NeZero H]
variable {k : ℕ} {ψ : Space L H}
open Fock (slice_sector)

theorem empty_signed (hm : L*H = 2*N) (hs : 2 ≤ N) (he : spinCost θ ψ = 0) :
    0 ≤ signed N ψ := by
  have hz := (Bose.kernel θ ψ).mpr (spinCost_zero.mp he).1
  rw [signed_slices]
  refine sum_nonneg fun j _ => ?_
  rw [signed_sector N (slice_sector j ψ)]
  by_cases h0 : Fock.slice j ψ = 0
  · simp [h0]
  have hj : j ≤ N := by
    by_contra! h
    have hh := overfilled hm hs h (slice_sector j ψ) h0 θ
    apply hh.ne'
    apply (kinetic_zero θ _).mpr
    change hop (kin L H θ) (Fock.mask (· = j) ψ) = 0
    rw [← Bose.mask_hop,hz,map_zero]
  exact mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hj)) (sq_nonneg _)

theorem balance_include (K N : ℕ) (s : ℝ) (t : Twist) (ψ : Space L H) :
    balance t (fun _ => 1) s (includeSpin K ψ) + s*N*‖ψ‖^2 =
      spinCost t ψ + s*signed N ψ := by
  rw [balance_one,spinCost_eq,charge_spin,ip,spin_inner,signed,Fock.signed_eq,
    Fock.count_energy,Fock.energy]
  ring

theorem Affordable.spin (ha : Affordable P k s) (hm : L*H = 2*N) (hs : 2 ≤ N)
    (hw : ∀ z, 99/100 * wrapped L H (1/8192) z ≤ 1)
    (hu : Sampled L H θ) (hg : RootSamples L H θ P)
    (hn : n = Fintype.card (SiteId L H)) (hr : Reserve θ n (n+2+2) L H)
    (ψ : Space L H) : 0 ≤ spinCost θ ψ + s*signed N ψ := by
  obtain ⟨a,w,h⟩ := exists_least L H (n+2+2) n θ mild_one s
  have hz := ha.zero h (by omega) hw hu hg hr
  obtain ⟨φ,hφ⟩ := spin_range w (no_double hz)
  have hv : φ ≠ 0 := by
    intro e
    rw [e,map_zero] at hφ
    exact h.ne hφ.symm
  have he := h.value
  rw [← hφ,spinCost_eq] at hz
  rw [← hφ,spin_norm] at he
  have hb : -(s*N) ≤ a := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos (norm_pos_iff.mpr hv))
    linarith only [he,hz,balance_include (n+2) N s θ φ,
      mul_nonneg ha.small.1.le (empty_signed hm hs hz)]
  have hh := h.floor (includeSpin (n+2) ψ) ((spin_bound _ ψ).mono (hn ▸ Nat.le_add_right n 2))
  rw [spin_norm] at hh
  rw [← balance_include (n+2)]
  linarith only [hh,mul_le_mul_of_nonneg_right hb (sq_nonneg ‖ψ‖)]

def Localized (P : Envelope) := ∀ (L H : ℕ) [NeZero L] [NeZero H] (t : Twist), RootSamples L H t P

theorem charge_of_local (hg : Localized P) :
    ∃ s ∈ Set.Ioo (0:ℝ) (1/1000), ∃ m₀ : ℕ, ∀ (L H : ℕ) [NeZero L] [NeZero H],
      m₀ ≤ L → m₀ ≤ H → ∀ N : ℕ, L*H = 2*N → 2 ≤ N →
        ∀ t : Twist, ∀ ψ : Space L H, 0 ≤ spinCost t ψ + s*signed N ψ := by
  obtain ⟨k,s,ha⟩ := choose_radius P
  obtain ⟨r,hr⟩ := square_reserve
  obtain ⟨u,hu⟩ := short_sample
  obtain ⟨w,hw⟩ := wrapped_le
  refine ⟨s,ha.small,r+u+w,fun L H _ _ hl hh N hm hs t ψ => ?_⟩
  exact ha.spin hm hs (hw L H (by omega) (by omega)) (hu L H (by omega) (by omega) t)
    (hg L H t) rfl (hr L H (by omega) (by omega) _ _ (by omega) t) ψ

end FCI.Bose.Canonical
