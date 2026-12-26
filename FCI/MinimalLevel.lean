module

public import FCI.Minmax

/-!
# From a variational comparison at an unknown minimum to a gap

The comparison need not be valid for arbitrary trial states. It suffices
that every eigenvector outside the zero sector costs at least a fixed
price, or a fixed amount above any valid lower bound.
-/

@[expose] public section
noncomputable section
open Finset Module
open scoped InnerProductSpace
namespace FCI.Level
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {A : Module.End ℂ E} {W : Submodule ℂ E} {d : ℝ}

theorem bottom [Nontrivial E] (h : A.IsSymmetric) :
    ∃ (a : ℝ) (v : E), A v = (a:ℂ) • v ∧ v ≠ 0 ∧ ∀ w, a*‖w‖^2 ≤ form A w := by
  have : Nonempty (Fin (finrank ℂ E)) := Fin.pos_iff_nonempty.mp (finrank_pos_iff.mpr ‹_›)
  obtain ⟨i,_,hi⟩ := exists_min_image univ (h.eigenvalues rfl) univ_nonempty
  let b := h.eigenvectorBasis rfl
  refine ⟨_,_,h.apply_eigenvectorBasis rfl i,b.orthonormal.ne_zero i,fun w => ?_⟩
  rw [expansion h rfl,← b.repr.norm_map w,PiLp.norm_sq_eq_of_L2,mul_sum]
  exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hi j hj) (sq_nonneg _)

theorem gap_of_eigen (h : A.IsSymmetric)
    (he : ∀ a : ℝ, ∀ w, A w = (a:ℂ) • w → w ≠ 0 → w ∈ W ∨ d ≤ a)
    (v : E) (hv : v ∈ Wᗮ) : d*‖v‖^2 ≤ form A v := by
  let b := h.eigenvectorBasis rfl
  rw [expansion h rfl,← b.repr.norm_map v,PiLp.norm_sq_eq_of_L2,mul_sum]
  apply sum_le_sum
  intro i _
  rcases he _ _ (h.apply_eigenvectorBasis rfl i) (b.orthonormal.ne_zero i) with hw|hd
  · have hz : b.repr v i = 0 := (b.repr_apply_apply v i).trans
      ((W.mem_orthogonal v).mp hv _ hw)
    change _ * ‖b.repr v i‖^2 ≤ _ * ‖b.repr v i‖^2
    rw [hz,norm_zero,zero_pow (by decide),mul_zero,mul_zero]
  · exact mul_le_mul_of_nonneg_right hd (sq_nonneg _)

theorem improve_min [Nontrivial E] (h : A.IsSymmetric) (hd : 0 < d)
    (he : ∀ b : ℝ, (∀ v, b*‖v‖^2 ≤ form A v) → ∀ a : ℝ, ∀ w, A w = (a:ℂ) • w →
      w ≠ 0 → (a = 0 ∧ w ∈ W) ∨ d ≤ a ∨ b+d ≤ a) :
    (∀ v, 0 ≤ form A v) ∧ (∀ v ∈ Wᗮ, d*‖v‖^2 ≤ form A v) := by
  obtain ⟨b,w,hw,hn,hb⟩ := bottom h
  have hp : 0 ≤ b := by
    rcases he b hb b w hw hn with ⟨hz,_⟩|hl|hl <;> linarith
  have h' (v) : 0*‖v‖^2 ≤ form A v :=
    (mul_le_mul_of_nonneg_right hp (sq_nonneg _)).trans (hb v)
  refine ⟨fun v => by simpa only [zero_mul] using h' v, gap_of_eigen h ?_⟩
  intro a v hv hn'
  rcases he 0 h' a v hv hn' with ⟨_,hu⟩|hl|hl
  · exact Or.inl hu
  · exact Or.inr hl
  · exact Or.inr (by simpa using hl)

end FCI.Level
