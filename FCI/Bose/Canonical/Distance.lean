module

public import FCI.MinimalLevel
public import FCI.RealPairing

/-!
# A square bound on an invariant space gives a nearby exact null vector
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical

open Hol Level
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {A : Module.End ℂ E} {S : Submodule ℂ E} {d : ℝ}

theorem square_distance (hs : A.IsSymmetric)
    (hp : ∀ u, 0 ≤ ip u (A u)) (hq : ∀ u, d * ip u (A u) ≤ ‖A u‖^2) (v : E) :
    ∃ w, A w = 0 ∧ d*‖v-w‖^2 ≤ ip v (A v) := by
  let W := LinearMap.ker A
  have he (a : ℝ) (w : E) (hw : A w = (a:ℂ) • w) (hn : w ≠ 0) : w ∈ W ∨ d ≤ a := by
    by_cases hz : a = 0
    · left
      exact LinearMap.mem_ker.mpr (by simp only [hw,hz,Complex.ofReal_zero,zero_smul])
    right
    have ht : ip w (A w) = a * ‖w‖^2 := by rw [hw,ip_right,ip_self]
    have hu : ip w (A w) ≠ 0 := by rw [ht]; exact mul_ne_zero hz (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))
    apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (hp w) hu.symm)
    refine (hq w).trans_eq ?_
    rw [ht,hw,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,sq,mul_assoc]
  have hz := LinearMap.mem_ker.mp (W.starProjection_apply_mem v)
  refine ⟨_,hz,(gap_of_eigen hs he _ (W.sub_starProjection_mem_orthogonal v)).trans_eq ?_⟩
  rw [form,map_sub,hz,sub_zero,inner_sub_left,← hs (W.starProjection v) v,hz,inner_zero_left,sub_zero,ip]

theorem on_space (hs : A.IsSymmetric) (hi : ∀ v ∈ S, A v ∈ S)
    (hp : ∀ u ∈ S, 0 ≤ ip u (A u)) (hq : ∀ u ∈ S, d * ip u (A u) ≤ ‖A u‖^2)
    (v : E) (hv : v ∈ S) :
    ∃ w ∈ S, A w = 0 ∧ d*‖v-w‖^2 ≤ ip v (A v) := by
  have ha : (A.restrict hi).IsSymmetric := fun u w => hs u w
  obtain ⟨w,hw,he⟩ := square_distance (d:=d) ha (fun u => hp u u.2)
    (fun u => hq u u.2) ⟨v,hv⟩
  exact ⟨w,w.2,congrArg Subtype.val hw,he⟩

end FCI.Bose.Canonical
