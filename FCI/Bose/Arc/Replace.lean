module

public import FCI.Bose.Arc.Control
public import FCI.KernelCharge
public import FCI.PhysicalKernel

/-!
# Unsigned substitution of spin sites with disjoint fibres
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical.Arc
open Fock (State Sector charge slice slice_sector slices_sum)
open Matrix
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {n : ℕ} {v w : State ι} {u : State κ}

structure Branch (ι κ : Type) where
  f : κ → ι
  c : κ → ℂ

namespace Branch

variable (e : Branch ι κ)

def entry (s : Finset κ) (v : State ι) :=
  if (s.image e.f).card = s.card then (∏ i ∈ s, e.c i) * v (s.image e.f) else 0

def op : State ι →ₗ[ℂ] State κ where
  toFun v := WithLp.toLp 2 (fun s => e.entry s v)
  map_add' := by
    intros
    apply PiLp.ext
    intro s
    change e.entry s _ = e.entry s _ + e.entry s _
    simp only [entry,PiLp.add_apply,mul_add]
    split <;> simp
  map_smul' := by
    intro a v
    apply PiLp.ext
    intro s
    change e.entry s _ = a • e.entry s _
    simp only [entry,PiLp.smul_apply,smul_eq_mul]
    split <;> ring

theorem at_set (v : State ι) (s : Finset κ) : e.op v s = e.entry s v := rfl

theorem empty (v : State ι) : e.op v ∅ = v ∅ := by simp [at_set,entry]

theorem sector (h : Sector n v) : Sector n (e.op v) := by
  intro s hs
  rw [at_set,entry] at hs
  split at hs
  · next he => exact he.symm.trans (h _ (right_ne_zero_of_mul hs))
  exact (hs rfl).elim

theorem lower (i : κ) (v : State ι) :
    Bose.lower i (e.op v) = e.c i • e.op (Bose.lower (e.f i) v) := by
  apply PiLp.ext
  intro s
  simp only [lower_at,PiLp.smul_apply,at_set,entry,smul_eq_mul]
  by_cases hi : i ∈ s
  · simp [hi,mem_image_of_mem e.f hi]
  rw [ite_eq_right hi,image_insert,prod_insert hi]
  by_cases he : e.f i ∈ s.image e.f
  · have hh : (insert (e.f i) (s.image e.f)).card ≠ (insert i s).card := by
      rw [insert_eq_of_mem he,card_insert_of_notMem hi]
      exact (Nat.lt_succ_of_le card_image_le).ne
    rw [ite_eq_right hh]; simp [he]
  · simp only [card_insert_of_notMem he,card_insert_of_notMem hi,Nat.add_right_cancel_iff,ite_eq_right he]
    split <;> ring

def mat : Matrix κ ι ℂ := Matrix.of fun i j => if e.f i = j then e.c i else 0

omit [Fintype κ] [DecidableEq κ] in
theorem row (i : κ) (v : State ι) :
    Bose.row (e.mat i) v = e.c i • Bose.lower (e.f i) v := by
  simp [mat,row_apply,ite_smul]

theorem pull (f : κ → ℂ) (v : State ι) :
    Bose.row f (e.op v) = e.op (Bose.row (f ᵥ* e.mat) v) := by
  have he : Bose.row (f ᵥ* e.mat) v = ∑ i, f i • Bose.row (e.mat i) v := by
    simp only [row_apply,vecMul,dotProduct,sum_smul,smul_sum,mul_smul]
    rw [sum_comm]
  rw [he,row_apply,map_sum]
  exact sum_congr rfl fun i _ => by rw [e.lower,e.row,map_smul,map_smul]

theorem lower_sector (hv : Sector (n+1) v) (i : ι) : Sector n (Bose.lower i v) := by
  intro s hs
  rw [lower_at] at hs
  split at hs
  · exact (hs rfl).elim
  next hi =>
    have h := hv _ hs
    rw [card_insert_of_notMem hi] at h
    omega

end Branch

end FCI.Bose.Canonical.Arc
