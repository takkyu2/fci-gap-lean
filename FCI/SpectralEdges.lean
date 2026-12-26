module

public import FCI.IslandLevels
public import FCI.BandDC

/-!
# Bounds for each index on either side of a moving spectral gap
-/

@[expose] public section
noncomputable section
open Real Module Finset
namespace FCI.Level

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {A : Module.End ℂ E} {c η δ : ℝ}

theorem Levels.edges (h : Levels A c η δ) (ha : A.IsSymmetric)
    (i : Fin (finrank ℂ E)) :
    (i.rev.val < 3 → ha.eigenvalues rfl i ∈ Set.Icc (c-η) (c+η)) ∧
    (3 ≤ i.rev.val → c+δ ≤ ha.eigenvalues rfl i) := by
  obtain ⟨_,hd,hl,hu,ho,_⟩ := h
  let e := fun i : Fin (finrank ℂ E) => ha.eigenvalues rfl i.rev
  have hm : Monotone e := fun _ _ h => ha.eigenvalues_antitone rfl (Fin.rev_le_rev.mpr h)
  rw [← show e i.rev = ha.eigenvalues rfl i by simp [e]]
  refine ⟨fun hi => ⟨?_,?_⟩,fun hi => ?_⟩
  · exact le_trans (show c-η ≤ e ⟨0,by omega⟩ from hl) (hm (Nat.zero_le _))
  · exact (hm (show i.rev ≤ (⟨2,by omega⟩ : Fin (finrank ℂ E)) from
      show i.rev.val ≤ 2 by omega)).trans hu
  · exact le_trans (show c+δ ≤ e ⟨3,hd⟩ from ho) (hm hi)

theorem Levels.bottom (h : Levels A c η δ) (ha : A.IsSymmetric)
    (v : E) : (c-η)*‖v‖^2 ≤ form A v := by
  obtain ⟨_,hd,hl,_⟩ := h
  let b := ha.eigenvectorBasis rfl
  rw [expansion ha rfl,← b.repr.norm_map v,PiLp.norm_sq_eq_of_L2,mul_sum]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact le_trans (show c-η ≤ ha.eigenvalues rfl (⟨0,by omega⟩ : Fin (finrank ℂ E)).rev
    from hl) (ha.eigenvalues_antitone rfl (by simp [Fin.le_def,Fin.val_rev]; omega))

end FCI.Level
