module

public import FCI.Anchored

/-!
# A volume-independent local threshold for common-kernel perturbations

In the second alternative the terms kill only the triplet, and a
separate bound on holes is then required. Both alternatives allow
non-translation-invariant interactions.
-/

@[expose] public section
noncomputable section
namespace FCI.Box
open Cooling Fock Level

theorem local_budget {μ C l M : ℝ} {a : ℕ} (hμ : 0 < μ) (hc : 0 ≤ C)
    (h : M*l^a ≤ μ*(1/(2*(1+C)))) : C/μ*l^a*M ≤ 1/2 := by
  have he := mul_le_mul_of_nonneg_left h hc
  field_simp at he ⊢
  apply le_of_mul_le_mul_right _ (show 0 < 1+C by positivity)
  linarith only [he,hμ]

theorem uniform_local_gap :
    ∃ μ₀ d : ℝ, 0 < μ₀ ∧ 0 < d ∧ ∃ m₀ : ℕ,
    ∀ ν > 0, ∀ q ≥ 10, ∀ Z ≥ (0:ℝ), ∃ j > 0,
    ∀ (L H N : ℕ) [NeZero L] [NeZero H], m₀ ≤ L → m₀ ≤ H → L*H = 3*N →
    ∀ (t : Twist), ∀ μ ∈ Set.Ioc 0 μ₀, ∀ (l M : ℝ) (Y : Cell L H → EndC L H),
    M*l^(q+8) ≤ μ*j →
    (Tests (LinearMap.ker (auxOp L H t)) ν l M Y ∨
      HoleTest L H N t (q+8) Z ∧ Tests (ground L H t N) ν l M Y) →
    Anchored t N (μ*d) (displaced t μ N Y) := by
  obtain ⟨μ₁,d,hμ₁,hd,m₁,h₁⟩ := uniform_lower 0
  obtain ⟨μ₂,hμ₂,m₂,h₂⟩ := uniform_relative
  refine ⟨min μ₁ μ₂,d/2,lt_min hμ₁ hμ₂,half_pos hd,max 7 (max m₁ m₂),
    fun ν hv q hq Z hz => ?_⟩
  obtain ⟨C,hC,h⟩ := h₂ ν hv q hq Z hz
  refine ⟨1/(2*(1+C)),by positivity,?_⟩
  intro L H N hL hH hl hh hm t μ hu l M Y he hy
  have hw := unrestricted (le_of_max_le_left hl) (le_of_max_le_left hh) hm
  have ha : max m₁ m₂ ≤ min L H :=
    le_min (le_of_max_le_right hl) (le_of_max_le_right hh)
  have hp := h₁ _ (le_of_max_le_left ha) L H N hw μ ⟨hu.1,(le_min_iff.mp hu.2).1⟩
  have hb := local_budget hu.1 hC he
  obtain ⟨hk,ht⟩ := h L H N ((le_min_iff.mp (le_of_max_le_right ha)).1)
    ((le_min_iff.mp (le_of_max_le_right ha)).2) hm t μ ⟨hu.1,(le_min_iff.mp hu.2).2⟩
  rw [← mul_div_assoc]
  rcases hy with hy | ⟨hh',hy⟩
  · exact hk.displace (fun _ hw => LinearMap.mem_ker.mpr
      (aux_kills (ZeroMode.aux_null hw))) hp (mul_pos hu.1 hd) hm hw.large hy hb
  exact (ht hh').displace le_rfl hp (mul_pos hu.1 hd) hm hw.large hy hb

end FCI.Box
