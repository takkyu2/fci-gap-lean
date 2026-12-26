module

public import FCI.CoverAverage
public import FCI.ChargeTransfer

/-!
# Signed comparison from a uniform auxiliary charge bound alone

No hypothesis about perturbative stability or a local inverse is used.
-/

@[expose] public section
noncomputable section
namespace FCI.Box
open Fock Level

variable {A m₀ : ℕ} {b β d : ℝ}

theorem ChargeBound.start (h : ChargeBound A m₀ b) (hb : 0 ≤ b)
    {U : Finset ℂ} (hu : Net U) : StageBound A U .three (-(b*(1+8*netFactor))) := by
  refine ⟨1,zero_lt_one,m₀,?_⟩
  intro m hm L H N hL hH hw t v
  linarith only [h m hm L H N hw t v,mul_le_mul_of_nonneg_left (hu.aux_meter t v) hb,
    stage_nn U .three t v]

theorem ChargeBound.controls (h : ChargeBound A m₀ b) (hb : 0 ≤ b) :
    ∃ k > 0, ∃ C > 0, ∃ m₁, Controls A k C m₁ := by
  obtain ⟨U,hu⟩ := net_exists
  obtain ⟨k,hk,C,hc,m₁,hm⟩ := (h.start hb hu).positive hu
  have hp : 0 < 1+8*netFactor := by have := netFactor_pos; positivity
  refine ⟨k/(1+8*netFactor),div_pos hk hp,C,hc,m₁,?_⟩
  intro m hm' L H N hL hH hw t v
  have ht := hm m hm' L H N hw t v
  rw [stage_three] at ht
  rw [div_mul_eq_mul_div,div_le_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_left (hu.aux_meter t v) hk.le,
    mul_le_mul_of_nonneg_right ht hp.le]

theorem ChargeBound.o5 (h : ChargeBound A m₀ b) (hb : 0 ≤ b) : UniformO5 A := by
  obtain ⟨_,hk,_,hc,_,h'⟩ := h.controls hb
  exact h'.o5 hk hc

theorem penalized_shift {L H N : ℕ} [NeZero L] [NeZero H] {t : Twist}
    {g : Space L H} (hg : g ∈ ground L H t N) (β : ℝ) (v : Space L H) :
    penalized N β t (v-g) = penalized N β t v := by
  have hz : ZeroMode t N g := hg
  have hx : signed N (v-g) = signed N v := by
    simp only [signed,surplus,deficit,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases he : g s = 0
    · simp [he]
    · simp [hz.sector s he]
  have hy : excessCost t (v-g) = excessCost t v := by
    simp only [excessCost,(lower_proj t).compl.count,map_sub,hz.low _,sub_zero]
  have hp (z) : Jets.pair (row t) (v-g) z = Jets.pair (row t) v z := by
    have ht := hz.pair z
    simp only [Jets.pair,Jets.w₂,map_sub] at ht ⊢
    rw [ht,sub_zero]
  simp only [penalized,aux,hx,hy,contact,density,hp]

/-- A gap of the penalized auxiliary Hamiltonian already supplies the
one-sided charge estimate, since it vanishes on the triplet. -/
theorem AuxGap.charge_bound (h : AuxGap A m₀ β d) (hβ : 0 < β) (hd : 0 < d) :
    ChargeBound A m₀ β⁻¹ := by
  intro m hm L H N hL hH hw t v
  have ht := h m hm L H N hw t _ ((ground L H t N).sub_starProjection_mem_orthogonal v)
  rw [penalized_shift (Submodule.starProjection_apply_mem (ground L H t N) v),penalized] at ht
  have hh := (mul_nonneg hd.le (sq_nonneg _)).trans ht
  rw [neg_mul,← div_eq_inv_mul,← neg_div,div_le_iff₀ hβ]
  linarith only [hh]

theorem AuxGap.physical (h : AuxGap A m₀ β d) (hβ : 0 < β) (hd : 0 < d) :
    ∃ μ > 0, ∃ δ > 0, ∃ m₁, ∀ m ≥ m₁, ∀ (L H N : ℕ) [NeZero L] [NeZero H],
      Region A m L H N → ∀ t : Twist,
        Cluster (parent L H t μ N) 0 δ ∧
        Cluster (E := ↥(chargeSpace L H N))
          (compress (chargeSpace L H N) (parent L H t μ N)) 0 δ := by
  obtain ⟨_,hk,_,hc,m₂,hu⟩ := (h.charge_bound hβ hd).controls (by positivity)
  obtain ⟨μ,hμ,δ,hδ,hh⟩ := hu.physical hk hc hβ hd h
  exact ⟨μ,hμ,δ,hδ,max m₂ m₀,hh⟩

end FCI.Box
