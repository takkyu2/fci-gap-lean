module

public import FCI.HoleSector

/-!
# The terminal functional on a sum of local observables

The initial vector may superpose all particle numbers. Only the tests
and the target sector are subject to charge constraints.
-/

@[expose] public section
noncomputable section
open Finset Real
namespace FCI.Box
open Fock Cooling

variable {L H N : ℕ} [NeZero L] [NeZero H] {t : Twist} {q : ℕ}
    {p : Pulse (Space L H)} {μ c D Z ν : ℝ}

theorem ZeroMode.aux_null {v : Space L H} (h : ZeroMode t N v) : aux t v = 0 := by
  rw [aux,excessCost,low_iff.mp h.low,contact_zero.mpr h.pair,add_zero]

theorem Cooled.dark (h : Cooled p t N μ c D) : Dark p (ground L H t N) :=
  fun v hv => (h.relax.1 v).trans (aux_kills (ZeroMode.aux_null hv))

theorem Cooled.initial (h : Cooled p t N μ c D) (hc : 1 ≤ c) (v : Space L H) :
    Cooling.val p.rate v ≤ D*energy (parent L H t μ N) v := by
  rw [h.relax.form]
  exact (le_mul_of_one_le_left (aux_nn t v) hc).trans (h.detectors v)

theorem Cooled.hole_test (h : Cooled p t N μ c D) (hc : 1 ≤ c) (hz : 0 ≤ Z)
    (hz' : HoleTest L H N t (q+8) Z) (hv : 0 < ν) (v : Space L H) :
    TerminalBound p (ground L H t N) ν q v
      (holeFactor ν (q+8) * Z * (D * energy (parent L H t μ N) v)) := by
  intro l M Y hy
  have hf := holeFactor_nn hv (q+8)
  have hl := zero_le_one.trans (hy 0).1.one
  have hm := (hy 0).1.nn
  have he := h.transfer (zero_le_one.trans hc) (by positivity)
    hy.conserves (hz'.defect (by omega) hz hy) v
  have hu : p.limit (∑ x, Y x) v = ∑ x, p.limit (Y x) v :=
    map_sum (h.gap.functional v) Y univ
  rw [← hu]
  exact he.trans_eq (by ring)

variable {P : LocalRates}

def LocalRates.tripletCost (P : LocalRates) (q : ℕ) (Z : ℝ) :=
  2 * (holeFactor P.ν (q+8) * Z) + P.overhead q

theorem LocalRates.tripletCost_nn (P : LocalRates) (q : ℕ) (hz : 0 ≤ Z) :
    0 ≤ P.tripletCost q Z :=
  add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (holeFactor_nn P.decay (q+8)) hz))
    (P.overhead_nn q)

theorem LocalCooling.triplet (h : LocalCooling P p) (hp : Cooled p t N μ c D) (hc : 1 ≤ c)
    (hq : 10 ≤ q) (hz : 0 ≤ Z) (hz' : HoleTest L H N t (q+8) Z) (v : Space L H) :
    FormBound (ground L H t N) P.ν q v
      (P.tripletCost q Z * (D * energy (parent L H t μ N) v)) := by
  have hi := hp.initial hc v
  have hb := mul_nonneg (mul_nonneg (holeFactor_nn P.decay (q+8)) hz) ((p.rate_nn v).trans hi)
  refine (h.absorb hp.dark hq hb (hp.hole_test hc hz hz' P.decay v)).mono ?_
  rw [LocalRates.tripletCost,add_mul,mul_assoc 2]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hi (P.overhead_nn _))

end FCI.Box
