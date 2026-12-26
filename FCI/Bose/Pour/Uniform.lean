module

public import FCI.Bose.Pour.Comparison
public import FCI.Bose.Canonical.SpinGap

/-!
# Uniform penalty gap from the compression estimate and the physical tilt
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

theorem dense_norm (N : ℕ) (v : Space L H) :
    ‖v‖^2 ≤ ‖mask (N ≤ ·) v‖^2 + deficit N v := by
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,deficit,← sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  by_cases hs : N ≤ s.card
  · simp [mask_at,hs,Nat.sub_eq_zero_of_le hs]
  · have h : (1:ℝ) ≤ (↑(N-s.card:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ N-s.card by omega)
    simpa only [mask_at,ite_eq_right hs,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add] using
      le_mul_of_one_le_left (sq_nonneg ‖v s‖) h

theorem dense_sector (N : ℕ) (v : Space L H) : AtLeast N (mask (N ≤ ·) v) := by
  intro s hs
  by_contra hn
  exact hs (by simp [mask_at,hn])

theorem dense_perp {v : Space L H} (hv : v ∈ (Bose.ground L H t N)ᗮ) :
    mask (N ≤ ·) v ∈ (Bose.ground L H t N)ᗮ := by
  rw [Submodule.mem_orthogonal] at hv ⊢
  intro w hw
  have he : mask (N ≤ ·) w = w := by
    apply PiLp.ext; intro s
    by_cases h : w s = 0
    · simp [mask_at,h]
    · simp [mask_at,(show Dark t N w from hw).sector s h]
  rw [← mask_symm,he]
  exact hv w hw

variable [NeZero L] [NeZero H]

theorem dense_penalty (t : Twist) (N : ℕ) (v : Space L H) :
    penalty L H N t (mask (N ≤ ·) v) ≤ energy (hop (kin L H t)) v := by
  rw [penalty,deficit_zero.mpr (dense_sector N v),add_zero]
  conv_rhs => rw [energy_split (N ≤ ·) (fun w => mask_hop _ w (kin L H t)) v]
  exact le_add_of_nonneg_right (kinetic_nn t _)

theorem uniform_penalty :
    ∃ b ≥ (1:ℝ), ∃ m : ℕ, ∀ (L H : ℕ) [NeZero L] [NeZero H],
      m ≤ L → m ≤ H → ∀ (N : ℕ), L*H = 2*N → 3 ≤ N →
      ∀ (t : Twist) (v : Space L H),
        spinCost t v + surplus N v ≤ b * penalty L H N t v ∧
        surplus N v ≤ b * energy (hop (kin L H t)) v ∧
        (v ∈ (Bose.ground L H t N)ᗮ → ‖v‖^2 ≤ 25*b*penalty L H N t v) := by
  obtain ⟨b,hb,m,hm⟩ := comparison
  obtain ⟨q,hq⟩ := Canonical.spin_gap
  refine ⟨b,hb,m+q,fun L H _ _ hL hH N he hn t v => ?_⟩
  have hh := hm L H (by omega) (by omega) N he hn t
  refine ⟨(hh v).1,(hh v).2,fun hv => ?_⟩
  have hs := hq L H (by omega) (by omega) N he hn t _ (dense_sector N v) (dense_perp hv)
  have hu := ((le_add_of_nonneg_right (excess_nn N _)).trans
    (hh (mask (N ≤ ·) v)).1).trans
      (mul_le_mul_of_nonneg_left (dense_penalty t N v) (zero_le_one.trans hb))
  rw [penalty]
  have hd := deficit_nonneg N v
  linarith only [hs,hu,dense_norm N v,hd,mul_le_mul_of_nonneg_right hb hd]

end FCI.Bose.Pour
