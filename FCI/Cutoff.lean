module

public import FCI.Rotation
public import FCI.Current

/-!
# The truncated unprojected model and a quantitative form estimate
-/

@[expose] public section
noncomputable section
open Real Matrix Finset Module
open scoped InnerProductSpace

namespace FCI.Level
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {A B : Module.End ℂ E} {ε δ : ℝ}

theorem Small.add (ha : Small A ε) (hb : Small B δ) : Small (A+B) (ε+δ) := by
  intro ψ
  rw [form_add,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (ha ψ) (hb ψ))

theorem Small.mono (ha : Small A ε) (he : ε ≤ δ) : Small A δ :=
  fun ψ => (ha ψ).trans (mul_le_mul_of_nonneg_right he (sq_nonneg _))

theorem Small.smul (ha : Small A ε) (s : ℝ) : Small ((s:ℂ) • A) (|s| * ε) := by
  intro ψ
  rw [form,LinearMap.smul_apply,inner_smul_right,Complex.re_ofReal_mul,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (ha ψ) (abs_nonneg _)

end FCI.Level

namespace FCI.Fock

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem dΓ_sub (A B : Matrix ι ι ℂ) : dΓ (A-B) = dΓ A - dΓ B := by
  simp only [dΓ,Matrix.sub_apply,sub_smul,sum_sub_distrib]

theorem Conserves.sub {ι : Type} [Fintype ι] [DecidableEq ι] {A B : Op ι}
    (ha : Conserves A) (hb : Conserves B) : Conserves (A-B) := by
  intro v
  rw [LinearMap.sub_apply,map_sub,ha,hb,LinearMap.sub_apply]

theorem Conserves.smul {ι : Type} [Fintype ι] [DecidableEq ι] {A : Op ι}
    (ha : Conserves A) (r : ℂ) : Conserves (r • A) := by
  intro v
  rw [LinearMap.smul_apply,map_smul,ha,LinearMap.smul_apply]

end FCI.Fock

namespace FCI.Box
open _root_.FCI.Frame Fock Level Harmonic

def truncated (L H R : ℕ) (t : Twist) (μ : ℝ) (N : ℕ) :=
  physical (fold L H t (cut R)) μ N

variable {L H : ℕ}

theorem fold_adjoint (A : ℝ → ℝ → Two) (t : Twist)
    (ha : ∀ x y, (A x y)ᴴ = A x y) :
    (fold L H t A).IsHermitian := by
  unfold Matrix.IsHermitian fold
  rw [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_mul,blocks_adj,
    ← Matrix.mul_assoc]
  simp only [fibre,ha]
  rfl

theorem truncated_symm (R : ℕ) (t : Twist) (μ : ℝ) (N : ℕ) :
    (truncated L H R t μ N).IsSymmetric :=
  Level.symm (physical_adj (fold_adjoint _ _ (fun x y => cut_symm R (x,y))) _ _)

theorem fold_sub (A B : ℝ → ℝ → Two) (t : Twist) :
    fold L H t (fun x y => A x y - B x y) = fold L H t A - fold L H t B := by
  unfold fold fibre
  rw [blocks_sub,Matrix.mul_sub,Matrix.sub_mul]

theorem truncate_diff (R : ℕ) (t : Twist) (μ : ℝ) (N : ℕ) :
    truncated L H R t μ N - parent L H t μ N =
      dΓ (fold L H t (fun x y => cut R x y - h x y)) := by
  rw [fold_sub,dΓ_sub]
  unfold truncated parent hopping physical bare
  abel

theorem truncated_smooth (L H R N : ℕ) (μ : ℝ) :
    Berry.Smooth (fun t => matrixOf (truncated L H R t μ N)) :=
  physical_smooth (fold_smooth _ _ (cut_smooth R)) μ N

variable [NeZero L] [NeZero H]

theorem cutoff_bound {R : ℕ} {ε : ℝ}
    (he : ∀ x y i j, ‖h x y i j - cut R x y i j‖ ≤ ε)
    (t : Twist) (μ : ℝ) (N : ℕ) :
    Small (truncated L H R t μ N - parent L H t μ N) (4*(L:ℝ)*H*ε) := by
  have hh (x y i j) : ‖(cut R x y - h x y) i j‖ ≤ ε := by
    rw [Matrix.sub_apply,norm_sub_rev]
    exact he x y i j
  rw [truncate_diff]
  intro ψ
  exact (Complex.abs_re_le_norm _).trans (fold_bound hh t ψ)

omit [NeZero L] [NeZero H] in
theorem cutoff_all :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      (∀ s ≤ r, ∀ R, weightedTail s R ≤ exp (-(r-s)*R) * C) ∧
      ∀ (L H : ℕ) [NeZero L] [NeZero H] (R : ℕ) (t : Twist) (μ : ℝ) (N : ℕ),
      Small (truncated L H R t μ N - parent L H t μ N) (errorScale L H R r C) := by
  obtain ⟨r,C,hr,hc,_,hs,he⟩ := cut_estimates
  exact ⟨r,C,hr,hc,hs,fun _ _ _ _ R => cutoff_bound (he R)⟩

end FCI.Box
