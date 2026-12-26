module

public import FCI.CoarseTest
public import FCI.ParentBlind

/-!
# Complex local readout on a general charge subspace
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
namespace FCI.Box
open Cooling Fock Screen Flow Flow.Resolution


variable {L H N : ℕ} [NeZero L] [NeZero H] {K μ δ r M j a ε η s m b ρ : ℝ}
  {A B W : EndC L H} {T : Submodule ℂ (Space L H)} {x : Cell L H} {t : Twist}
  {hr : 0 < r} {w : Filtering.Window δ}

theorem Blind.charged_form (h : Blind T m ε) (ht : T ≤ chargeSpace L H N) (he : 0 ≤ ε)
    (ha : A ∈ carSpace (sites (inside x m))) :
    BoundedBy (centeredPart T A) (ε*‖A‖) := by
  let W := T
  obtain ⟨B,hb,hs,hn,hd⟩ := symmetric_part ha
  have hh (v) (hv : v ∈ W) : Cooling.val B v = 2*Cooling.val A v :=
    hd N v (mem_sector.mp (ht hv))
  intro v
  have hp := W.starProjection_apply_mem v
  have hi := h x B hb hs _ hp
  rw [deviation_two hh hp,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hi
  rw [centeredPart_form]
  have hj := hi.trans (mul_le_mul (mul_le_mul_of_nonneg_left hn he)
    (pow_le_pow_left₀ (norm_nonneg _) (W.norm_starProjection_apply_le v) 2)
    (sq_nonneg _) (by positivity))
  unfold W at hj
  linarith only [hj]

theorem Blind.charged_norm (h : Blind T m ε) (ht : T ≤ chargeSpace L H N) (he : 0 ≤ ε)
    (ha : A ∈ carSpace (sites (inside x m))) :
    ‖centeredPart T A‖ ≤ 2*ε*‖A‖ := by
  have hi := h.charged_form ht he ((carSpace _).smul_mem Complex.I ha)
  rw [centeredPart_smul,norm_smul,Complex.norm_I,one_mul] at hi
  rw [mul_assoc]
  exact (h.charged_form ht he ha).norm_le hi (by positivity)


end FCI.Box
