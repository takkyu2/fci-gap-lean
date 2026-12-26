module

public import FCI.JetCensus
public import FCI.Sector

/-!
# Credit and cost of a physical occupation measurement

When both orbitals are occupied, the credit uses only orbital zero. This
accounts explicitly for the missing double-occupation term.
-/

@[expose] public section
noncomputable section
open Finset
open scoped InnerProductSpace
namespace FCI.Fock

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem occ_norm (i : ι) (v : State ι) :
    ‖occ i v‖^2 = ‖ann i v‖^2 := by
  have h : occ i (occ i v) = occ i v := by
    ext s
    by_cases hh : i ∈ s <;> simp [occ_at,hh]
  have ha : LinearMap.adjoint (occ i) = occ i := by
    simp [occ,LinearMap.adjoint_comp]
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),← LinearMap.adjoint_inner_right,
    ha,h,occ,LinearMap.comp_apply,← ann_inner]
  exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _).symm

def part (i : ι) (v : State ι) (s : Finset ι) := if i ∈ s then ‖v s‖^2 else 0

theorem part_eq (i : ι) (v : State ι) :
    ∑ s, part i v s = ‖ann i v‖^2 := by
  rw [← occ_norm,PiLp.norm_sq_eq_of_L2]
  exact sum_congr rfl fun s _ => by by_cases h : i ∈ s <;> simp [part,occ_at,h]

theorem part_pair {i j : ι} (h : i ≠ j) (v : State ι) :
    ∑ s, part i (occ j v) s = ‖ann j (ann i v)‖^2 := by
  rw [part_eq,← occ_ann h.symm,occ_norm]

def tag (i j : ι) (r u w : ℕ) (s : Finset ι) :=
  if i ∈ s then u else if j ∈ s then w else r

def branch (f : ℂ → State ι) (s : Finset ι) := fun z => f z s

theorem branch_total (f : ℂ → State ι) :
    Repair.total (branch f) = fun z => ‖f z‖^2 :=
  funext fun z => (PiLp.norm_sq_eq_of_L2 _ (f z)).symm

theorem branch_diff {f : ℂ → State ι} (hf : Differentiable ℂ f) (s : Finset ι) :
    Differentiable ℂ (branch f s) := (observe s).differentiable.comp hf

theorem tag_credit {i j : ι} (hij : i ≠ j) (r u w : ℕ) (f : ℂ → State ι) (z : ℂ) :
    Repair.credit (branch f) (tag i j r u w) z =
      r * ‖f z‖^2 + ((u:ℝ)-r) * ‖ann i (f z)‖^2 +
      ((w:ℝ)-r) * (‖ann j (f z)‖^2 - ‖ann j (ann i (f z))‖^2) := by
  rw [← part_pair hij,← part_eq,← part_eq,PiLp.norm_sq_eq_of_L2,
    ← sum_sub_distrib,mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro s _
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;>
    simp [tag,part,occ_at,hi,hj,branch] <;> ring

end FCI.Fock
