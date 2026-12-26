module

public import FCI.Bose.Pour.Stage
public import FCI.Bose.Chemical

/-!
# Finite-density comparison on all charge sectors, including the overfilled part
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Pour
open Fock Box Grid
open _root_.FCI.Frame (Site Z)
variable {L H N n j : ℕ} {U : Finset ℂ} {P : Envelope} {t : Twist} {c : ℂ}
open Canonical (spinHigh spinCost)
variable {k C ε : ℝ}

theorem spin_nn (t : Twist) (v : Space L H) [NeZero L] [NeZero H] :
    0 ≤ spinCost t v := by
  rw [spinCost,← Canonical.spinContact_eq 0]
  exact add_nonneg (Canonical.contact_nn ..) (high_nn ..)

theorem excess_nn (N : ℕ) (v : Space L H) : 0 ≤ surplus N v :=
  sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

/-- The pair energy on all charge sectors is controlled by upper-band
weight plus the positive part of the missing charge. -/
theorem finite_density :
    ∃ b ≥ (1:ℝ), ∃ m : ℕ, ∀ (L H : ℕ) [NeZero L] [NeZero H],
      m ≤ L → m ≤ H → ∀ (N : ℕ), L*H = 2*N → 3 ≤ N →
      ∀ (t : Twist) (v : Space L H),
        spinCost t v + surplus N v ≤ b * (spinHigh t v + deficit N v) := by
  obtain ⟨U,hu⟩ := cover_exists
  obtain ⟨k,hk,C,hC,m,hm⟩ := hu.positive
  let a := 1 + (8*ratio+1)/k
  have hr := ratio_pos
  have ha : 1 ≤ a := le_add_of_nonneg_right (by positivity)
  have ha' : 0 ≤ a := zero_le_one.trans ha
  have hka : 8*ratio+1 ≤ a*k := by
    unfold a
    rw [add_mul,div_mul_cancel₀ _ hk.ne']
    linarith only [hk]
  refine ⟨a*(1+C),one_le_mul_of_one_le_of_one_le ha (by linarith),m,
    fun L H _ _ hL hH N he hn t v => ?_⟩
  have hs := hm L H hL hH N he hn t v
  rw [signed] at hs
  have hd := deficit_nonneg N v
  have hh := high_nn t v
  have ht := (hu.test_bound t v).trans
    (mul_le_mul_of_nonneg_right hka (test_nn ..))
  have hv := le_mul_of_one_le_left (excess_nn N v) ha
  linarith only [ht,hv,mul_le_mul_of_nonneg_left hs ha',mul_nonneg ha' hh,
    mul_nonneg (mul_nonneg ha' hC.le) hd]

theorem excess_shift (N : ℕ) (v : Space L H) : surplus N (above N v) = surplus N v := by
  apply sum_congr rfl
  intro s _
  by_cases h : N < s.card
  · simp [above,mask_at,h]
  · simp [Nat.sub_eq_zero_of_le (not_lt.mp h)]

theorem comparison :
    ∃ b ≥ (1:ℝ), ∃ m : ℕ, ∀ (L H : ℕ) [NeZero L] [NeZero H],
      m ≤ L → m ≤ H → ∀ (N : ℕ), L*H = 2*N → 3 ≤ N →
      ∀ (t : Twist) (v : Space L H),
        spinCost t v + surplus N v ≤ b * penalty L H N t v ∧
        surplus N v ≤ b * energy (hop (kin L H t)) v := by
  obtain ⟨b,hb,m,hm⟩ := finite_density
  refine ⟨b,hb,m,fun L H _ _ hL hH N he hn t v => ?_⟩
  have hu (w : Space L H) : spinHigh t w ≤ energy (hop (kin L H t)) w := by
    have h : 2 * spinHigh t w ≤ _ := upper_cost t w
    linarith only [h,high_nn t w]
  have hh := hm L H hL hH N he hn t
  have hp := zero_le_one.trans hb
  refine ⟨(hh v).trans (mul_le_mul_of_nonneg_left (add_le_add_left (hu v) _) hp),?_⟩
  have hs := hh (above N v)
  rw [excess_shift,deficit_zero.mpr (above_dense N v),add_zero] at hs
  exact (le_add_of_nonneg_left (spin_nn t _)).trans (hs.trans
    (mul_le_mul_of_nonneg_left ((hu _).trans (above_bound t N v)) hp))

end FCI.Bose.Pour
