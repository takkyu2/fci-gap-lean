module

public import FCI.DenseAbsorb
public import FCI.DemandBound

/-!
# A uniform bound linear in the number of missing particles
-/

@[expose] public section
noncomputable section
open Real Finset
namespace FCI.Box
open Cooling Fock Screen


set_option exponentiation.threshold 12000

theorem uniform_counting {K r : ℝ} (hk : 1 ≤ K) (hr : 0 < r)
    {q : ℕ} (hq : 2048*2051 ≤ q) :
    ∃ C ≥ (0:ℝ), ∃ m₀ : ℕ, ∀ (L H N : ℕ) [NeZero L] [NeZero H],
    m₀ ≤ min L H → (max L H:ℕ) ≤ K*(min L H:ℕ) → L*H = 3*N →
    ∀ t : Twist, DemandBound L H N t r q C := by
  obtain ⟨δ,hd,hs⟩ := Motion.sparse_alternative hk hr hq
  obtain ⟨d⟩ := Dense.design hr hd.1
  obtain ⟨C,hc,he⟩ := hs d.m
  obtain ⟨m₀,hm⟩ := he (d.T+⌈4*d.price⌉₊)
  refine ⟨max C (2*C*d.price),(zero_le_one.trans hc).trans (le_max_left ..),m₀,?_⟩
  intro L H N _ _ hl hk' hm' t n hn
  have hh : 0 ≤ (N:ℝ)-n := sub_nonneg.mpr (Nat.cast_le.mpr hn.le)
  rcases hm L H N hl hk' hm' t n hn with h|⟨B,hB,hf,b,l,S,X,v,ha,⟨j,hj⟩,hs'⟩
  · exact h.trans (mul_le_mul_of_nonneg_right (le_max_left ..) hh)
  · exact (Dense.absorb hc hf hB hj hn hm' ha hs').trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) hh)

end FCI.Box
