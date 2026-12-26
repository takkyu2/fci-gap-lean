module

public import FCI.Model
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.LinearCombination

/-!
# Finite CAR in the occupation basis

A configuration is a subset of the physical orbitals. The order fixes only
the signs of the basis vectors. No particle-number or band restriction is
made on the Hilbert space.
-/

@[expose] public section
noncomputable section
open Finset
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Fock

variable {ι : Type*} [Fintype ι]

theorem key_inj : Function.Injective (key (ι := ι)) :=
  Fin.val_injective.comp (Fintype.equivFin ι).injective

@[simp] theorem phase_mul (i : ι) (s : Finset ι) : phase i s * phase i s = 1 := by
  unfold phase
  rw [← mul_pow]
  simp

@[simp] theorem conj_phase (i : ι) (s : Finset ι) : conj (phase i s) = phase i s := by
  simp [phase]

variable [DecidableEq ι]

theorem phase_insert {i : ι} {s : Finset ι} (hi : i ∉ s) (j : ι) :
    phase j (insert i s) = if key i < key j then - phase j s else phase j s := by
  unfold phase
  rw [filter_insert]
  split
  · rw [card_insert_of_notMem (by simp [hi]), pow_succ, mul_neg_one]
  · rfl

@[simp] theorem phase_erase (i : ι) (s : Finset ι) : phase i (s.erase i) = phase i s := by
  simp [phase, filter_erase, erase_eq_of_notMem]

theorem exchange {i j : ι} {s : Finset ι} (hij : i ≠ j) (hi : i ∉ s) (hj : j ∉ s) :
    phase i s * phase j (insert i s) = -(phase j s * phase i (insert j s)) := by
  rw [phase_insert hi, phase_insert hj]
  rcases lt_or_gt_of_ne (key_inj.ne hij) with h | h
  · simp [h, not_lt_of_ge h.le, mul_comm]
  · simp [h, not_lt_of_ge h.le, mul_comm]

theorem ann_at (i : ι) (ψ : State ι) (s : Finset ι) :
    ann i ψ s = if i ∈ s then 0 else phase i s * ψ (insert i s) := rfl

theorem create_at (i : ι) (ψ : State ι) (s : Finset ι) :
    create i ψ s = if i ∈ s then phase i s * ψ (s.erase i) else 0 := rfl

def flip (i : ι) (s : Finset ι) := if i ∈ s then s.erase i else insert i s

omit [Fintype ι] in
theorem flip_flip (i : ι) : Function.Involutive (flip i) := by
  intro s
  by_cases hi : i ∈ s
  · simp [flip, hi, insert_erase hi]
  · simp [flip, hi, erase_insert hi]

theorem ann_inner (i : ι) (ψ φ : State ι) :
    ⟪ann i ψ, φ⟫_ℂ = ⟪ψ, create i φ⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  apply Fintype.sum_equiv (Function.Involutive.toPerm _ (flip_flip i))
  intro s
  change ⟪ann i ψ s, φ s⟫_ℂ = ⟪ψ (flip i s), create i φ (flip i s)⟫_ℂ
  by_cases hi : i ∈ s
  · simp [flip, hi, ann_at, create_at]
  · simp [flip, hi, ann_at, create_at, RCLike.inner_apply, erase_insert hi,
      phase_insert hi, mul_assoc, mul_left_comm]

theorem ann_ann (i j : ι) (ψ : State ι) :
    ann i (ann j ψ) = -ann j (ann i ψ) := by
  apply PiLp.ext
  intro s
  by_cases hij : i = j
  · subst j
    simp [ann_at]
  by_cases hi : i ∈ s
  · simp [ann_at, hi]
  by_cases hj : j ∈ s
  · simp [ann_at, hj]
  simp only [ann_at, PiLp.neg_apply, mem_insert, hij, Ne.symm hij, hi, hj,
    or_self, ite_false, ← mul_assoc, exchange hij hi hj, neg_mul, insert_comm j i]

theorem occ_at (i : ι) (ψ : State ι) (s : Finset ι) :
    occ i ψ s = if i ∈ s then ψ s else 0 := by
  by_cases hi : i ∈ s
  · simp [occ, create_at, ann_at, hi, insert_erase hi, ← mul_assoc]
  · simp [occ, create_at, hi]

theorem ann_create (i j : ι) (ψ : State ι) :
    ann i (create j ψ) + create j (ann i ψ) = if i = j then ψ else 0 := by
  apply PiLp.ext
  intro s
  by_cases hij : i = j
  · subst j
    change ann i (create i ψ) s + occ i ψ s = _
    by_cases hi : i ∈ s
    · simp [occ_at, ann_at, hi]
    · simp [occ_at, ann_at, create_at, hi, phase_insert hi, erase_insert hi, ← mul_assoc]
  by_cases hi : i ∈ s
  · simp [ann_at, create_at, hi, hij]
  by_cases hj : j ∈ s
  · have h := exchange hij (s := s.erase j) (by simp [hi]) (by simp)
    rw [phase_erase, insert_erase hj, ← erase_insert_of_ne hij, phase_erase] at h
    simp only [PiLp.add_apply, ann_at, create_at, hi, hj, hij, Ne.symm hij, mem_insert,
      mem_erase, ite_false, or_true, ite_true, and_false, erase_insert_of_ne hij, PiLp.zero_apply]
    rw [← mul_assoc, ← mul_assoc, ← add_mul]
    suffices phase i s * phase j (insert i s) + phase j s * phase i (s.erase j) = 0 by
      rw [this, zero_mul]
    linear_combination phase i s * phase i (s.erase j) * h -
      phase i s * phase j (insert i s) * phase_mul i (s.erase j) -
      phase j s * phase i (s.erase j) * phase_mul i s
  · simp [ann_at, create_at, hi, hj, hij, Ne.symm hij]

end FCI.Fock
