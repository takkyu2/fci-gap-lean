module

public import FCI.RelativeFour

/-!
# Only odd spectator differences survive
-/

@[expose] public section
noncomputable section
open Finset Real
namespace FCI.Cert

theorem odd_sum {E : Type*} [AddCommMonoid E] (d : ℕ) (f : ℕ → E)
    (he : ∀ r ≤ d, Even r → f r = 0) :
    ∑ r ∈ range (d+1), f r = ∑ h ∈ range (dim d), f (2*h+1) := by
  rw [← sum_filter_of_ne (p := fun r => ¬ Even r) (fun r hr hr' h => hr'
    (he r (Nat.le_of_lt_succ (mem_range.mp hr)) h))]
  refine sum_bij' (fun r _ => r/2) (fun h _ => 2*h+1) ?_ ?_ ?_ ?_ ?_
  all_goals
    intro i hi
    simp only [mem_filter,mem_range,dim,Nat.even_iff] at hi ⊢
    first | omega | congr 1; omega

end FCI.Cert

namespace FCI.Box
open Hol
open Cert (Index₂ orders dim u rot jointFact splitFact)

variable {L H : ℕ} (t : Deformation) (v : Space L H)

theorem line_anti (f g : Index L H → ℂ) (w : Space L H) :
    line t f (line t g w) = -line t g (line t f w) := by
  simp only [line_apply,map_sum,map_smul,smul_sum]
  rw [sum_comm,← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [down_anti,smul_neg,smul_neg,smul_comm]

theorem dressed_anti (x : ℂ) : Jets.Anti (dressed L H t x) :=
  fun _ _ _ => line_anti t _ _ _

theorem uJet_anti (x : ℂ) : Jets.Anti (uJet L H t x) := by
  intro i j w
  rw [uJet_line,uJet_line,line_anti]

theorem fourColumn_flip {T p j k : ℕ} (h : p+j+k=T) :
    fourColumn t v T ⟨p,k⟩ = (-1:ℂ) • fourColumn t v T ⟨p,j⟩ := by
  simp only [fourColumn,show T-p-k=j by omega,show T-p-j=k by omega]
  rw [← pack_smul L H (fourJet_cont t v p j k)]
  congr 1
  funext x
  rw [fourJet,fourJet,triJet,triJet,uJet_anti t x,neg_one_smul]

def slaterColumn (d r : ℕ) :=
  ∑ i ∈ orders d, ((jointFact d i * rot d d r i.1 i.2 : ℝ):ℂ) • fourColumn t v d i

def relColumn (d r : ℕ) :=
  ((u d r / 4^d:ℝ):ℂ) • slaterColumn t v d r

theorem slaterColumn_even {r : ℕ} (hr : Even r) (d : ℕ) :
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
    rw [hf,Cert.rot_flip hh,hr.neg_one_pow,one_mul,fourColumn_flip t v hh,
      neg_one_smul,smul_neg]
  have hx : (2:ℂ) • slaterColumn t v d r = 0 := by
    rw [two_smul,← neg_eq_iff_add_eq_zero,← ht]
  exact (smul_eq_zero.mp hx).resolve_left (by norm_num)

theorem relColumn_even {r : ℕ} (hr : Even r) (d : ℕ) : relColumn t v d r = 0 := by
  rw [relColumn,slaterColumn_even t v hr,smul_zero]

end FCI.Box
