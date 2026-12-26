module

public import FCI.PatchForm

/-!
# A real-linear trace of an edge, counting crossing terms from both ends
-/

@[expose] public section
noncomputable section
open Real Finset
open scoped Fin.CommRing
namespace FCI.Box.Patch
open _root_.FCI.Frame Cooling Fock Screen Harmonic


namespace Change

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {f : ι ↪ κ} (q : Change f)

def pick (i j : κ) : ℂ →L[ℝ] ℝ :=
  q.φ.comp (((ContinuousLinearMap.id ℂ ℂ).smulRight (link i j)).restrictScalars ℝ)

def both (i j : κ) : ℂ →L[ℝ] ℝ := times f j • q.pick i j

theorem pick_bound (i j : κ) (c : ℂ) : |q.pick i j c| ≤ 4*‖c‖ := by
  refine (q.bound (c • link i j)).trans ?_
  rw [norm_smul]
  exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg _)
    (link_bound ..)) (by norm_num : (0:ℝ) ≤ 2)).trans (by linarith [norm_nonneg c])

theorem both_bound (i j : κ) (c : ℂ) : |q.both i j c| ≤ 4*‖c‖ := by
  change |times f j * q.φ (c • link i j)| ≤ _
  rw [abs_mul]
  have ht : |times f j| ≤ 2 := by unfold times; split <;> norm_num
  refine (mul_le_mul ht (q.bound _) (abs_nonneg _) (by norm_num)).trans ?_
  rw [norm_smul,← mul_assoc]
  exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg _)
    (link_bound ..)) (by norm_num : (0:ℝ) ≤ 2*2)).trans_eq (by ring)

theorem both_in (i j : ι) : q.both (f i) (f j) = q.pick (f i) (f j) := by
  rw [both,times_eq,one_smul]

theorem pick_zero (i : κ) (hi : i ∉ univ.map f) (j : κ) (hj : j ∉ univ.map f) (c : ℂ) :
    q.pick i j c = 0 :=
  q.away ((link_support (S := (univ.map f)ᶜ) (mem_compl.mpr hi) (mem_compl.mpr hj)).smul c)
    disjoint_compl_left

theorem outer {A : Matrix κ κ ℂ} (ha : A.IsHermitian) :
    q.φ (boundedOp (dΓ A)) = ∑ i, ∑ j, q.both (f i) j (A (f i) j) := by
  have hs (i j : κ) : q.pick i j (A i j) = q.pick j i (A j i) := by
    change q.φ (A i j • link i j) = q.φ (A j i • link j i)
    have he : star (A i j) = A j i := congrFun (congrFun ha.eq j) i
    rw [← q.adj (A i j • link i j),star_smul,he,link_adj]
  simp only [second,map_sum]
  exact sum_pairs f (fun i j => q.pick i j (A i j)) hs (fun i hi j hj => q.pick_zero i hi j hj _)

theorem inner [DecidableEq ι] (p : Fibres f) (A : Matrix ι ι ℂ) :
    q.φ (p.includeOp (boundedOp (dΓ A))) = ∑ i, ∑ j, q.pick (f i) (f j) (A i j) := by
  simp only [second,map_sum,map_smul,link_include]; rfl

end Change

end FCI.Box.Patch
