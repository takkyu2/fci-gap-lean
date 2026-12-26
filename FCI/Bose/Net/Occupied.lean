module

public import FCI.Bose.Net.Slide

/-!
# An occupied-site correction drops out of the lowering norm
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Net

open Fock
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} {v w : State ι}

theorem same_norm (i : ι) (v : State ι) : ‖lower i v‖ = ‖ann i v‖ := by
  have h : ‖lower i v‖^2 = ‖ann i v‖^2 := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
      InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
      lower_inner,raise_lower,ann_inner]
    rfl
  exact le_antisymm (le_of_sq_le_sq h.le (norm_nonneg _)) (le_of_sq_le_sq h.ge (norm_nonneg _))

theorem combine {a b : ℝ} (hv : Sector (n+1) v) (hw : Sector (n+1) w)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ i, ‖lower i w‖ ≤ a*‖lower i v‖ + b*‖v‖) :
    ‖w‖ ≤ (a+Fintype.card ι*b)*‖v‖ := by
  apply hv.reassemble hw ha hb
  simpa only [same_norm] using h

theorem hop_sector (hv : Sector n v) (A : Matrix ι ι ℂ) : Sector n (hop A v) := by
  rw [hop_rows]
  cases n with
  | zero =>
    simp only [row_apply,take_none hv,smul_zero,sum_const_zero,map_zero]
    exact fun s hs => (hs rfl).elim
  | succ n => exact Sector.sum fun i => put_site (take_sector hv _) _

theorem lower_hop (A : Matrix ι ι ℂ) (i : ι) (v : State ι) :
    lower i (hop A v) = hop A (lower i v) + row (A i) v - (2:ℂ) • occ i (row (A i) v) := by
  rw [hop_rows,hop_rows,map_sum]
  have he (j : ι) : lower i (raise j (row (A j) v)) =
      raise j (row (A j) (lower i v)) +
        if j = i then row (A j) v - (2:ℂ) • occ j (row (A j) v) else 0 := by
    by_cases h : j = i
    · subst j
      rw [row_lower,raise_lower,lower_raise,ite_eq_left rfl,two_smul]
      abel
    rw [lower_raise_ne (Ne.symm h),row_lower,ite_eq_right h,add_zero]
  simp only [he,sum_add_distrib]
  simp [← add_sub_assoc]

theorem ignore_occ (i : ι) (v w z : State ι)
    (he : lower i v = w + (2:ℂ) • occ i z) : ‖lower i v‖ ≤ ‖w‖ := by
  by_cases h : lower i v = 0
  · rw [h,norm_zero]; exact norm_nonneg _
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr h)
  have hi : ⟪lower i v,occ i z⟫_ℂ = 0 := by
    rw [← raise_lower,← lower_inner,lower_sq,inner_zero_left]
  have hu : ⟪lower i v,lower i v⟫_ℂ = ⟪lower i v,w⟫_ℂ := by
    conv_lhs => rhs; rw [he]
    rw [inner_add_right,inner_smul_right,hi,mul_zero,add_zero]
  rw [← sq,InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),hu]
  exact (Complex.re_le_norm _).trans (norm_inner_le_norm ..)


end FCI.Bose.Net
