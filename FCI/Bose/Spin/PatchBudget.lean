module

public import FCI.Bose.Spin.PatchPay

/-!
# The initial rate and terminal debt together cost only the perimeter and holes
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin.Patch
open Box _root_.FCI.Frame Cooling Fock Screen Harmonic Box.Patch
open scoped Fin.CommRing

section
structure Resources where
  P : LocalRates
  r : Short.Rate
  μ : ℝ
  c : ℝ
  C : ℝ
  pos : 0 < μ
  one : 1 ≤ c
  top : 0 < C
  m₀ : ℕ
  cool : ∀ (L H N : ℕ) [NeZero L] [NeZero H], m₀ ≤ L → m₀ ≤ H → L*H = 2*N →
    ∀ s : Twist, ∃ p : Station L H, LocalCooling P p ∧ Cooled p s N μ c C

theorem resources : Nonempty Resources := by
  obtain ⟨μ,hμ,c,hc,C,hC,m₀,h⟩ := uniform_cooling
  obtain ⟨r⟩ := Short.rates
  exact ⟨Relax.rates,r,μ,c,C,hμ,hc,hC,m₀,h⟩

namespace Resources

variable (R : Resources)

def budget := R.C*(R.μ+4*(R.r.C/R.r.r))

theorem budget_pos : 0 < R.budget :=
  mul_pos R.top (add_pos_of_pos_of_nonneg R.pos
    (mul_nonneg (by norm_num) (div_nonneg R.r.nn R.r.pos.le)))
variable {L H D n N J : ℕ} [NeZero L] [NeZero H] [NeZero D]
    {hL : L ≤ D} {hH : H ≤ D} {v : Space L H} {w : Space D D} {s t : Twist}
    {p : Station L H} {b : Station D D}
    (a : Fibres (orb (embed hL hH)))

theorem paid (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hg : v ∈ ground L H s n) (hk : w ∈ ground D D t J)
    (hn : n ≤ N) (hN : L*H = 2*N) (hmin : R.m₀ ≤ min L H)
    (hb : Cooled b t J R.μ R.c R.C) :
    averageValue (a.replace v w) b.rate + finalValue (a.replace v w) b (costOp D D J) ≤
      R.budget*((N-(n:ℝ))+(L+(H:ℝ))) := by
  obtain ⟨hl,hh⟩ := le_min_iff.mp hmin
  obtain ⟨_,_,hp⟩ := R.cool L H N hl hh hN s
  have he (x : Space D D) : Cooling.val b.rate x + b.limit (costOp D D J) x ≤
      R.C*Cooling.val (boundedOp (hard D D t R.μ J)) x := by
    exact hb.joint x
  have h := sum_le_sum (s := univ) (fun j _ => he (a.replace v w j))
  rw [sum_add_distrib,← mul_sum] at h
  refine h.trans ((mul_le_mul_of_nonneg_left
    (parent_cost a R.r hv hw hg hk hp) R.top.le).trans ?_)
  unfold budget
  rw [mul_assoc R.C]
  refine mul_le_mul_of_nonneg_left ?_ R.top.le
  have h₁ := mul_nonneg (show 0 ≤ 4*(R.r.C/R.r.r) from
    mul_nonneg (by norm_num) (div_nonneg R.r.nn R.r.pos.le))
    (sub_nonneg.mpr (Nat.cast_le.mpr hn) : 0 ≤ (N:ℝ)-n)
  linarith only [h₁,mul_nonneg R.pos.le (show 0 ≤ (L:ℝ)+H by positivity)]

end Resources
end

end FCI.Bose.Spin.Patch
