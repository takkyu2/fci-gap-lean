module

public import FCI.CenterTest

/-!
# Exponential local indistinguishability at any fixed aspect bound
-/

@[expose] public section
noncomputable section
open Real Filter
namespace FCI.Box
open Fock Screen

variable {L H : ℕ} [NeZero L] [NeZero H] {V : Submodule ℂ (Space L H)} {m ε : ℝ}

/-- Indistinguishability by self-adjoint, charge-conserving tests. The ball
is measured in the physical lattice and the trace is divided by three. -/
def Blind (V : Submodule ℂ (Space L H)) (m ε : ℝ) :=
  ∀ (x : Cell L H) (A : EndC L H), Supported (sites (inside x m)) 0 A → star A = A →
    ∀ v ∈ V, |deviation V v A| ≤ ε*‖A‖*‖v‖^2

theorem blind_of_unit (hm : 1 ≤ m)
    (h : ∀ (x : Cell L H) (A : EndC L H), Mesh.Test x m A →
      ∀ v ∈ V, |deviation V v A| ≤ ε*‖v‖^2) : Blind V m ε := by
  intro x A ha hs v hv
  by_cases he : A = 0
  · simp [he]
  have hp := norm_pos_iff.mpr he
  let c := ‖A‖⁻¹
  have hc : 0 < c := inv_pos.mpr hp
  have heq : c • A = (c:ℂ) • A := by
    apply ContinuousLinearMap.ext
    intro w
    rw [smul_apply,smul_apply,Complex.coe_smul]
  have ht : Mesh.Test x m (c • A) := by
    refine ⟨hm,?_,?_,?_⟩
    · rw [heq]
      exact ha.smul _
    · rw [norm_smul,Real.norm_eq_abs,abs_of_pos hc,show c = ‖A‖⁻¹ from rfl,inv_mul_cancel₀ hp.ne']
    · rw [heq,star_smul,Complex.star_def,Complex.conj_ofReal,hs]
  have hi := h x _ ht v hv
  rw [map_smul,smul_eq_mul,abs_mul,abs_of_pos hc,show c = ‖A‖⁻¹ from rfl,inv_mul_le_iff₀ hp] at hi
  exact hi.trans_eq (by ring)

theorem uniform_blind (K : ℝ) :
    ∃ ρ > 0, ∃ a > 0, ∃ m₀ : ℕ,
    ∀ (L H N : ℕ) [NeZero L] [NeZero H], m₀ ≤ min L H →
    (max L H:ℕ) ≤ K*(min L H:ℕ) → L*H = 3*N →
    ∀ t : Twist, Blind (ground L H t N) (ρ*(min L H:ℕ)) (exp (-a*(min L H:ℕ))) := by
  obtain ⟨P,a,ha,hi⟩ := Mesh.interior (30*K)
  obtain ⟨m₁,h₁⟩ := eventually_atTop.mp (hi.and (eventually_ge_atTop 1))
  have hr := zero_lt_one.trans_le P.reach_ge
  let ρ := (30*P.reach)⁻¹
  have hp : 0 < ρ := by unfold ρ; positivity
  obtain ⟨m₀,h₀⟩ := exists_nat_ge (m₁/ρ)
  refine ⟨ρ,hp,a*ρ,mul_pos ha hp,m₀,?_⟩
  intro L H N hL hH hm hk hn t
  let M : ℝ := (min L H : ℕ)
  have hb : m₁ ≤ ρ*M := by
    rw [mul_comm,← div_le_iff₀ hp]
    exact h₀.trans (Nat.cast_le.mpr hm)
  obtain ⟨h,hs⟩ := h₁ _ hb
  have he : 30*(P.reach*(ρ*M)) = M := by unfold ρ; field_simp
  have he' : 30*K*P.reach*(ρ*M) = K*M := by linarith only [congrArg (K * ·) he]
  rw [← neg_mul a ρ,mul_assoc]
  apply blind_of_unit hs
  intro x A ht v hv
  exact h.everywhere hn (he.le.trans (Nat.cast_le.mpr (min_le_left _ _)))
    (he.le.trans (Nat.cast_le.mpr (min_le_right _ _)))
    ((Nat.cast_le.mpr (le_max_left L H)).trans (hk.trans he'.ge))
    ((Nat.cast_le.mpr (le_max_right L H)).trans (hk.trans he'.ge)) ht hv

end FCI.Box
