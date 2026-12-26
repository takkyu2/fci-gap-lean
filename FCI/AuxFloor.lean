module

public import FCI.Uniform

/-!
# Uniform gap above every zero mode

No restriction to the third-filled sector or the aspect ratio enters the bound.
-/

@[expose] public section
noncomputable section
open Finset Module
open scoped InnerProductSpace
namespace FCI.Box
open Fock Level

variable {L H N : ℕ} [NeZero L] [NeZero H] {t : Twist} {a γ R s : ℝ}

theorem FarSquare.coercive (h : FarSquare L H t R γ) (v : Space L H) :
    γ * aux t v ≤ ‖auxOp L H t v‖^2 :=
  (le_add_of_nonneg_right (retained_nn t R v)).trans (h v)

theorem FarSquare.orthogonal (h : FarSquare L H t R γ) (v : Space L H)
    (hv : v ∈ (LinearMap.ker (auxOp L H t))ᗮ) : γ*‖v‖^2 ≤ aux t v := by
  rw [← aux_energy]
  refine gap_of_eigen (aux_symm t) ?_ v hv
  intro a w hw _
  by_cases he : aux t w = 0
  · exact Or.inl (aux_kills he)
  right
  have he' := h.coercive w
  have hh : shiftedAux L H 0 0 t w = (a:ℂ) • w := by simpa [shiftedAux] using hw
  have hm := aux_mixed hh
  rw [zero_mul,add_zero] at hm
  rw [hm] at he'
  exact le_of_mul_le_mul_right he' (lt_of_le_of_ne (aux_nn t w) (Ne.symm he))

theorem FarSquare.distance (h : FarSquare L H t R γ) (v : Space L H) :
    γ*‖v-(LinearMap.ker (auxOp L H t)).starProjection v‖^2 ≤ aux t v := by
  let W := LinearMap.ker (auxOp L H t)
  have hz := LinearMap.mem_ker.mp (W.starProjection_apply_mem v)
  refine (h.orthogonal _ (W.sub_starProjection_mem_orthogonal v)).trans_eq ?_
  rw [← aux_energy,← aux_energy,energy,map_sub,hz,sub_zero,inner_sub_left,← aux_symm t (W.starProjection v) v,
    hz,inner_zero_left,sub_zero,energy]

theorem uniform_zero_gap :
    ∃ m₀ : ℕ, ∀ (L H : ℕ) [NeZero L] [NeZero H], m₀ ≤ L → m₀ ≤ H →
      ∀ t (v : Space L H), (1/200)*‖v-(LinearMap.ker (auxOp L H t)).starProjection v‖^2 ≤ aux t v := by
  obtain ⟨R,_,m₀,h⟩ := pair_square
  refine ⟨m₀,fun L H _ _ hl hh t v => ?_⟩
  have hf : FarSquare L H t R (1/200) := fun w => by
    rw [aux_decompose,LinearMap.add_apply,norm_add_sq (𝕜 := ℂ),aux]
    change _ ≤ _ + 2 * (⟪pairOp L H t w,high L H t w⟫_ℂ).re + _
    linarith only [retained_bound t R w,h L H hl hh t w,upper_nn t w]
  exact hf.distance v

end FCI.Box
