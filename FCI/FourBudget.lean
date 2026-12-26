module

public import FCI.FourDiag

/-!
# Total diagonal expenditure of the four-body certificate
-/

@[expose] public section
noncomputable section
open Finset Real
namespace FCI.Box
open Cert (dim u rawScale fourScale tax scaledC rows four Supported)
open Hol

variable {L H : ℕ} (t : Deformation) (v : Space L H)

def anchor (T : ℕ) := ∑ n ∈ range T, fourMass t v (n+1) 0

def OnRows := ∀ d, 1 ≤ d → d ≤ 26 →
  Supported d (fun h => slaterColumn t v d (2*h+1))

theorem anchor_nn (T : ℕ) : 0 ≤ anchor t v T :=
  sum_nonneg fun _ _ => fourMass_nn ..

theorem row_positive (hs : OnRows t v) {d : ℕ} (hd : 1 ≤ d) (hu : d ≤ 26) :
    0 ≤ ∑ i ∈ range (dim d), ∑ j ∈ range (dim d),
      rawScale d * (four rows d i j:ℝ) * rawGram t v d i j := by
  have h := Cert.support_form (Cert.all_four hd hu) (hs d hd hu)
  have hc : 0 < pairWeight := by unfold pairWeight; positivity
  refine (mul_nonneg (mul_pos (Cert.rawScale_pos d) hc).le h).trans_eq ?_
  simp only [mul_sum,rawGram]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem cost_tax (hs : OnRows t v) {d : ℕ} (hd : 1 ≤ d) (hu : d ≤ 26) :
    0 ≤ matrixCost t v d + 1/200000 * (∑ h ∈ range (dim d), fourMass t v d h)
      + 99/100 * fourMass t v d 0 := by
  refine (row_positive t v hs hd hu).trans_eq ?_
  trans ∑ h ∈ range (dim d), ((∑ g ∈ range (dim d),
    fourScale d * (scaledC rows d h g:ℝ) * relGram t v d h g) +
    tax h * fourMass t v d h)
  · refine sum_congr rfl fun h hh => ?_
    refine (sum_congr rfl fun g hg => raw_entry t v hh hg).trans ?_
    rw [sum_add_distrib,sum_ite_eq,ite_eq_left hh]
  have h₀ : 0 ∈ range (dim d) := by rw [mem_range,Cert.dim]; omega
  simp only [Cert.tax_eq,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq',
    ite_eq_left h₀,matrixCost,mul_sum,add_assoc]

theorem budget_sum [NeZero L] [NeZero H] (hs : OnRows t v) :
    0 ≤ crossCost t v + 1/200000 * fourTrace t v 26 + 99/100 * anchor t v 26 := by
  have h := sum_nonneg (s := range 26) (fun i hi =>
    cost_tax t v hs (d := i+1) (by omega) (mem_range.mp hi))
  rw [crossCost_eq,fourTrace,sum_range_succ' _ 26,sum_range_succ' _ 26]
  have he : matrixCost t v 0 = 0 := by simp [matrixCost,Cert.dim]
  rw [he,add_zero,show dim 0 = 0 by rfl,sum_range_zero,add_zero]
  simpa only [anchor,sum_add_distrib,← mul_sum] using h

theorem paid_cross [NeZero L] [NeZero H] {m : ℕ} (hl : m ≤ L) (hh : m ≤ H)
    (hm : FourSlack m) (hs : OnRows t v) :
    0 ≤ crossCost t v + 365/200000 * mContact t v + 99/100 * anchor t v 26 := by
  linarith only [budget_sum t v hs,fourTrace_bound t v hl hh hm]

end FCI.Box
