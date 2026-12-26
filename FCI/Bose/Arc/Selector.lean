module

public import FCI.Bose.Arc.Disjoint

/-!
# Recovering an original spin state from the range of a nonuniform split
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

namespace Branch

variable {e : Branch ι κ}

omit [DecidableEq ι] [DecidableEq κ] [Fintype κ] in
theorem row_rect (A : Matrix κ ι ℂ) {α : Type} [Fintype α] [DecidableEq α]
    (B : Matrix ι α ℂ) (i : κ) (u : State α) :
    Bose.row ((A*B) i) u = ∑ j, A i j • Bose.row (B j) u := by
  simp only [row_apply,Matrix.mul_apply,sum_smul,smul_sum,mul_smul]
  rw [sum_comm]

omit [Fintype κ] [DecidableEq κ] in
theorem row_split {α : Type} [Fintype α] [DecidableEq α]
    (B : Matrix ι α ℂ) (j : κ) (u : State α) :
    Bose.row ((e.mat*B) j) u = e.c j • Bose.row (B (e.f j)) u := by
  rw [row_rect]
  simp [mat,ite_smul]

namespace Pure
variable (h : e.Pure)

def select (h : e.Pure) : Branch κ ι where
  f i := (h.pick i).choose
  c i := (e.c (h.pick i).choose)⁻¹

omit [Fintype ι] [DecidableEq κ] in
theorem picked (i : ι) :
    e.f (h.select.f i) = i ∧ e.c (h.select.f i) ≠ 0 := (h.pick i).choose_spec

theorem commute {B : Matrix ι κ ℂ} (hu : Low (e.mat*B) u) (j : κ) :
    Bose.lower j (e.op (h.select.op u)) = e.op (h.select.op (Bose.lower j u)) := by
  have hx (i : ι) : Bose.lower i (h.select.op u) = h.select.op (Bose.row (B i) u) := by
    rw [h.select.lower,← hu.project,row_split,(h.picked _).1,map_smul]
    exact inv_smul_smul₀ (h.picked i).2 _
  rw [e.lower,hx,← hu.project j,row_split,map_smul,map_smul]

theorem recovers {B : Matrix ι κ ℂ} (hu : Low (e.mat*B) u) : e.op (h.select.op u) = u := by
  apply PiLp.ext
  intro s
  induction s using Finset.induction_on generalizing u with
  | empty => rw [empty,empty]
  | @insert i s hi ih =>
    have hx := congrArg (fun v : State κ => v s) (h.commute hu i)
    simpa only [lower_at,ite_eq_right hi] using (hx.trans (ih (hu.removal i)))

end Pure
end Branch

end FCI.Bose.Canonical.Arc
