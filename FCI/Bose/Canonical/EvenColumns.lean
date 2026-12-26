module

public import FCI.Bose.Canonical.RelativeFour
public import FCI.Bose.Cert.Form

/-!
# Symmetric exchange removes all odd spectator differences
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical
theorem even_sum {E : Type*} [AddCommMonoid E] (d : ℕ) (f : ℕ → E)
    (he : ∀ r ≤ d, Odd r → f r = 0) :
    ∑ r ∈ range (d+1), f r = ∑ h ∈ range (EvenCert.dim d), f (2*h) := by
  rw [← sum_filter_of_ne (p := fun r => ¬ Odd r) (fun r hr hr' h => hr'
    (he r (Nat.le_of_lt_succ (mem_range.mp hr)) h))]
  refine sum_bij' (fun r _ => r/2) (fun h _ => 2*h) ?_ ?_ ?_ ?_ ?_
  all_goals
    intro i hi
    simp only [mem_filter,mem_range,EvenCert.dim,Nat.odd_iff] at hi ⊢
    first | omega | congr 1; omega

open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Twist} {x y z : ℂ}
variable {v : Full L H K}
open JetSeries Radial

variable (t : Twist) (v : Full L H K)
open Cert (Index₂ orders u rot jointFact splitFact)

theorem fourColumn_flip {T p j k : ℕ} (h : p+j+k=T) :
    fourColumn t v T ⟨p,k⟩ = fourColumn t v T ⟨p,j⟩ := by
  simp only [fourColumn,show T-p-k=j by omega,show T-p-j=k by omega]
  congr 1
  funext x
  simp only [fourJet,triJet,uJet,LinearMap.smul_apply,map_smul]
  rw [dressed_comm t x k j,smul_comm]

def slaterColumn (d r : ℕ) :=
  ∑ i ∈ orders d, ((jointFact d i * rot d d r i.1 i.2 : ℝ):ℂ) • fourColumn t v d i

def relColumn (d r : ℕ) :=
  ((u d r / 4^d:ℝ):ℂ) • slaterColumn t v d r

theorem slaterColumn_odd {r : ℕ} (hr : Odd r) (d : ℕ) :
    slaterColumn t v d r = 0 := by
  have ht : slaterColumn t v d r = -slaterColumn t v d r := by
    unfold slaterColumn
    rw [Cert.orders_sum,← sum_neg_distrib]
    refine sum_congr rfl fun p hp => ?_
    rw [← sum_neg_distrib,← sum_range_reflect]
    refine sum_congr rfl fun j hj => ?_
    simp only [mem_range] at hp hj
    simp only [Nat.add_sub_cancel]
    have hh : p+j+(d-p-j)=d := by omega
    have hf : jointFact d ⟨p,d-p-j⟩ = jointFact d ⟨p,j⟩ := by
      simp only [jointFact,splitFact,show d-p-(d-p-j)=j by omega]
      ring
    rw [hf,Cert.rot_flip hh,hr.neg_one_pow,neg_one_mul,fourColumn_flip t v hh,
      mul_neg,Complex.ofReal_neg,neg_smul]
  have hx : (2:ℂ) • slaterColumn t v d r = 0 := by
    rw [two_smul,← neg_eq_iff_add_eq_zero,← ht]
  exact (smul_eq_zero.mp hx).resolve_left (by norm_num)

theorem relColumn_odd {r : ℕ} (hr : Odd r) (d : ℕ) : relColumn t v d r = 0 := by
  rw [relColumn,slaterColumn_odd t v hr,smul_zero]

end FCI.Bose.Canonical
