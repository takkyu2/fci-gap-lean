module

public import FCI.FourGram

/-!
# Summing the diagonal in a fixed total degree
-/

@[expose] public section
noncomputable section
open Finset Real
namespace FCI.Box
open Hol
open Cert (orders dim rot Index₂ triples form4 centerMass rotation jointFact u)

variable {L H : ℕ} (t : Deformation) (v : Space L H)

def fourMass (d h : ℕ) := 4^d / u d (2*h+1) * relGram t v d h h
def fourTrace (T : ℕ) := ∑ d ∈ range (T+1), ∑ h ∈ range (dim d), fourMass t v d h

theorem fourMass_nn (d h : ℕ) : 0 ≤ fourMass t v d h :=
  mul_nonneg (div_nonneg (by positivity) (Cert.u_pos ..).le) (relGram_nn ..)

theorem trace_entry {T d h g : ℕ} (hd : d ≤ T) (hh : h ∈ range (dim d))
    (hg : g ∈ range (dim d)) :
    ∑ i ∈ orders T, jointFact T i * (rotation T d h i * rotation T d g i *
        (centerMass T d * relGram t v d h g)) =
      if h=g then fourMass t v d h else 0 := by
  have hv : ∀ i, i ∈ range (dim d) → 2*i+1 ≤ d := by
    simp only [mem_range,Cert.dim]
    intro i hi
    omega
  simp only [Cert.rotation,← mul_assoc (jointFact T _),← sum_mul]
  rw [Cert.rot_trace (hv h hh) (hv g hg) hd]
  by_cases he : h=g
  · subst g
    rw [ite_eq_left rfl,ite_eq_left rfl,Cert.centerMass,fourMass,
      show (4:ℝ)^T = 4^d * 4^(T-d) by rw [← pow_add,Nat.add_sub_of_le hd]]
    have h' : ((T-d).factorial:ℝ) ≠ 0 := by positivity
    field_simp
  · simp [he]

theorem trace_formula [NeZero L] [NeZero H] (T : ℕ) :
    fourTrace t v T = ∑ i ∈ orders T, jointFact T i * colGram t v T i i := by
  symm
  trans ∑ i ∈ orders T, ∑ l ∈ triples T, jointFact T i *
    (rotation T l.1 l.2.1 i * rotation T l.1 l.2.2 i *
      (centerMass T l.1 * relGram t v l.1 l.2.1 l.2.2))
  · exact sum_congr rfl fun i hi => by rw [fourGram t v hi hi,mul_sum]
  rw [sum_comm,Cert.triples_sum,fourTrace]
  refine sum_congr rfl fun d hd => sum_congr rfl fun h hh => ?_
  refine Eq.trans (sum_congr rfl (fun g hg => trace_entry t v
    (Nat.le_of_lt_succ (mem_range.mp hd)) hh hg)) ?_
  rw [sum_ite_eq,ite_eq_left hh]

def unequal (T : ℕ) := (orders T).filter fun i => i.2 ≠ T-i.1-i.2

theorem unequal_count : (unequal 26).card = 364 := by decide +kernel

theorem trace_unequal [NeZero L] [NeZero H] (T : ℕ) :
    fourTrace t v T = ∑ i ∈ unequal T, jointFact T i * colGram t v T i i := by
  rw [trace_formula,unequal]
  refine (sum_subset (filter_subset ..) ?_).symm
  intro i hi hn
  simp only [mem_filter,hi,true_and,not_not] at hn
  have he : fourJet t v i.1 i.2 (T-i.1-i.2) = fun _ => 0 := by
    rw [← hn]
    exact funext fun x => Jets.square (uJet_anti t x) i.2 (vJet t v i.1 x)
  have hz : fourColumn t v T i = 0 := by
    rw [fourColumn,he,pack,dite_eq_left continuous_const]
    exact map_zero (ContinuousMap.toLp 2 (onPatch L H) ℂ)
  rw [colGram,hz,ip_self,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,mul_zero]

end FCI.Box
