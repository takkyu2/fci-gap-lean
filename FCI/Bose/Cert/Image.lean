module

public import FCI.Bose.Cert.Six
public import FCI.Bose.Cert.Symmetry
public import FCI.Bose.Cert.Sound

/-!
# Collision constraints for every symmetric four-particle column
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.EvenCert
open FCI.Cert

theorem on_image {d : ℕ} (hu : d ≤ 17) : onImage d = true := by
  by_cases h : d < 13
  · exact of_allN sym_small h
  have he := of_allN sym_large (show d-13 < 5 by omega)
  simpa only [Nat.add_sub_of_le (by omega : 13 ≤ d)] using he

theorem six_zero {d a b c e : ℕ} (hu : d ≤ 17) (ht : a+b+c+e=d) :
    admissible d (fun h => (six d a b c e h:ℝ)) := by
  have hh := on_image hu
  unfold onImage at hh
  have ha := of_allN hh (show a < d+1 by omega)
  have hb := of_allN ha (show b < d-a+1 by omega)
  have hc := of_allN hb (show c < d-a-b+1 by omega)
  simp only [show d-a-b-c=e by omega,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hc
  have hi := congrArg (fun z : Int => (z : ℝ)) hc.1
  simp only [isum_real,Int.cast_mul,Int.cast_zero] at hi
  exact ⟨hi,fun hd => by simp only [hc.2.resolve_left (by omega),Int.cast_zero]⟩

def tested (d : ℕ) (s : Finset ℕ) (f : Quad) (h : ℕ) :=
  sum4 s (picked d f (fun a b c => (product d a b c h:ℝ)))

def sixTest (d : ℕ) (f : Quad) (h : ℕ) : Quad := fun a b c e =>
  if a+b+c+e=d then f a b c e * six d a b c e h else 0

theorem tested_eq {f : Quad} (hf : Symmetric f) (d : ℕ) (s : Finset ℕ) (h : ℕ) :
    6 * tested d s f h = sum4 s (sixTest d f h) := by
  rw [tested,← pick_six hf]
  unfold sixTest
  simp only [six,Int.cast_add]

theorem tested_ok {f : Quad} (hf : Symmetric f) {d : ℕ} (hu : d ≤ 17)
    (s : Finset ℕ) : admissible d (tested d s f) := by
  constructor
  · suffices 6 * (∑ h ∈ range (dim d), (slope d h:ℝ) * tested d s f h) = 0 by
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    rw [mul_sum]
    simp only [mul_left_comm (6:ℝ) (_:ℝ) (tested _ _ _ _),tested_eq hf,sum4,mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun a _ => ?_
    rw [sum_comm]
    refine sum_eq_zero fun b _ => ?_
    rw [sum_comm]
    refine sum_eq_zero fun c _ => ?_
    rw [sum_comm]
    refine sum_eq_zero fun e _ => ?_
    by_cases ht : a+b+c+e=d
    · simp only [sixTest,ht,ite_true,mul_left_comm _ (f a b c e),
        ← mul_sum,(six_zero hu ht).1,mul_zero]
    · simp [sixTest,ht]
  · intro hd
    suffices 6 * tested d s f 0 = 0 by
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    rw [tested_eq hf,sum4]
    refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => sum_eq_zero fun c _ =>
      sum_eq_zero fun e _ => ?_
    by_cases ht : a+b+c+e=d
    · simp [sixTest,ht,(six_zero hu ht).2 hd]
    · simp [sixTest,ht]

end FCI.EvenCert
