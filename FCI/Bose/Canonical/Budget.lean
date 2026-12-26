module

public import FCI.Bose.Canonical.Anchor
public import FCI.Bose.Canonical.Raw

/-!
# The certified four-body sum is paid by the two positive moments
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Twist} {x y z : ℂ}
variable {v : Full L H K}
open JetSeries Radial

variable (t : Twist) (v : Full L H K)
open Cert (Index₂ orders u rot jointFact splitFact)
open EvenCert (dim)

def matrixCost (d : ℕ) := ∑ h ∈ range (dim d), ∑ g ∈ range (dim d),
    Cert.fourScale d * (EvenCert.scaledC EvenCert.rows d h g:ℝ) * relGram t v d h g

def rawGram (d : ℕ) :=
  EvenCert.base weight (fun h => slaterColumn t v d (2*h))

theorem relGram_eq (d h g : ℕ) :
    relGram t v d h g = EvenCert.normGram d h g (rawGram t v d) := by
  rw [relGram,relColumn,relColumn,ip_left,ip_right,EvenCert.normGram,rawGram,EvenCert.base]
  ring

theorem cost_upper {d : ℕ} (hd : d ≤ 17) :
    matrixCost t v d ≤ 1/40000 * (∑ h ∈ range (dim d), fourMass t v d h)
      + 4/5 * fourMass t v d 0 := by
  simp only [fourMass,matrixCost,relGram_eq,rawGram]
  exact EvenCert.cost_tax weight_pos.le hd (supported t v hd)

theorem budget [NeZero L] [NeZero H] :
    ∑ d ∈ range 18, matrixCost t v d ≤
      EvenCert.quadCost * fourth t v + 9/10 * near t v := by
  have h : ∑ d ∈ range 18, matrixCost t v d ≤
      1/40000 * fourTrace t v 17 + 4/5 * anchor t v 17 := by
    rw [fourTrace,anchor,mul_sum,mul_sum (a := 4/5),← sum_add_distrib]
    exact sum_le_sum fun d hd => cost_upper t v (Nat.le_of_lt_succ (mem_range.mp hd))
  exact h.trans (add_le_add (trace_upper t v)
    (by linarith only [anchor_lower t v,near_nn t v]))

end FCI.Bose.Canonical
