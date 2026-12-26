module

public import FCI.CensusWeight

/-!
# Bounding conditional jet errors without dividing by a probability
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.Fock

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem branch_jet {f : ℂ → State ι} (hf : Differentiable ℂ f) (s : Finset ι) (j : ℕ) :
    iteratedDeriv j (branch f s) = branch (iteratedDeriv j f) s := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    have h : Differentiable ℂ (iteratedDeriv j f) :=
      ContDiff.differentiable_iteratedDeriv j (hf.contDiff (n := ⊤)) (by simp)
    exact funext fun z => ((observe s).hasFDerivAt.comp_hasDerivAt z (h z).hasDerivAt).deriv

def price (r : ℕ) (f : ℂ → State ι) (z : ℂ) :=
  ∑ k ∈ range r, ‖iteratedDeriv k f z‖^2

def occupied (i : ι) (r : ℕ) (f : ℂ → State ι) (z : ℂ) :=
  ∑ k ∈ range r, ‖ann i (iteratedDeriv k f z)‖^2

theorem occupied_parts (i : ι) (r : ℕ) (f : ℂ → State ι) (z : ℂ) :
    occupied i r f z =
    ∑ s, ∑ k ∈ range r, part i (iteratedDeriv k f z) s := by
  simp_rw [occupied,← part_eq]
  rw [sum_comm]

theorem tag_expense (i j : ι) (r u w : ℕ) {f : ℂ → State ι}
    (hf : Differentiable ℂ f) (z : ℂ) :
    Repair.expense (branch f) (tag i j r u w) z ≤
      price r f z + occupied i u f z + occupied j w f z := by
  have he : price r f z = ∑ s, ∑ k ∈ range r, ‖iteratedDeriv k f z s‖^2 := by
    simp_rw [price,PiLp.norm_sq_eq_of_L2]
    rw [sum_comm]
  rw [he,occupied_parts,occupied_parts,← sum_add_distrib,← sum_add_distrib]
  unfold Repair.expense
  simp_rw [branch_jet hf]
  apply sum_le_sum
  intro s _
  have hn (d : ℕ) : 0 ≤ ∑ k ∈ range d, ‖iteratedDeriv k f z s‖^2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;>
    simp [tag,part,hi,hj,branch] <;> linarith [hn r, hn u, hn w]

end FCI.Fock
