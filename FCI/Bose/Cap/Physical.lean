module

public import FCI.Bose.Cap.Fixed
public import FCI.Bose.Canonical.Compression

/-!
# The fixed-cap detector energy is exactly the spin energy on the binary subspace
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Cap
open Box MeasureTheory Canonical Hol
variable {L H K n m : ℕ} {t s : Twist} {v w : Full L H K}
variable {c : ℕ} {a : ℝ} {u z : Full L H c} [NeZero L] [NeZero H]

theorem Design.two (p : Design) : 2 ≤ p.c := by
  have h := p.fund.large
  have he : 2 ≤ (p.c:ℝ) := by
    rw [p.fund.eq]
    exact le_trans (by norm_num : (2:ℝ) ≤ 2^5) (pow_le_pow_left₀ (by norm_num) h _)
  exact_mod_cast he

def Design.buffer (p : Design) := p.c-2

theorem Design.capacity (p : Design) : p.c = p.buffer+2 := (Nat.sub_add_cancel p.two).symm

omit [NeZero L] [NeZero H] in
theorem gate_binary (a : ℝ) {n : ℕ} (hn : n ≤ 1) : gate a n = 0 := by
  simp [gate,rise,show n-3=0 by omega]

omit [NeZero L] [NeZero H] in
theorem gate_spin (a : ℝ) (K : ℕ) (i : SiteId L H) (ψ : Space L H) :
    mark (K+2) i (gate a) (includeSpin K ψ) = 0 := by
  apply PiLp.ext
  intro s
  rw [mark_at]
  by_cases he : binary s
  · rw [gate_binary a (he i),Complex.ofReal_zero,zero_mul]; rfl
  rw [spin_zero ψ he,mul_zero]; rfl

theorem fee_spin (a : ℝ) (K : ℕ) (t : Twist) (ψ : Space L H) :
    fee a t (includeSpin K ψ) = spinCost t ψ := by
  simp only [fee,spinCost_eq,deterrent_ip,gate_spin,norm_zero,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,sum_const_zero,add_zero]

omit [NeZero L] [NeZero H] in
theorem fee_le (a : ℝ) (t : Twist) (u : Full L H c) : cost t u ≤ fee a t u := by
  rw [fee,deterrent_ip]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

omit [NeZero L] [NeZero H] in
theorem fee_nn (a : ℝ) (t : Twist) (u : Full L H c) : 0 ≤ fee a t u :=
  (cost_nn ..).trans (fee_le ..)

theorem fee_kernel (a : ℝ) (t : Twist) (u : Full L H (K+2)) :
    fee a t u = 0 ↔ ∃ ψ : Space L H, includeSpin K ψ = u ∧ spinCost t ψ = 0 := by
  constructor
  · intro hu
    have he : cost t u = 0 := (le_trans (fee_le a t u) hu.le).antisymm (cost_nn ..)
    obtain ⟨ψ,hψ⟩ := spin_range u (no_double he)
    exact ⟨ψ,hψ,by rw [← spinCost_eq K,hψ,he]⟩
  rintro ⟨ψ,rfl,hψ⟩
  rw [fee_spin,hψ]

end FCI.Bose.Cap
