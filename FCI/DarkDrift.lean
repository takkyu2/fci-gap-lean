module

public import FCI.DarkProbe

/-!
# Accumulated error of a probe up to local relaxation time
-/

@[expose] public section
noncomputable section
open Finset
open scoped InnerProductSpace
namespace FCI.Cooling.Pulse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {p : Pulse E} {M ε m P : ℝ} {u v : E} {A : Obs E}

def drift (m P M ε : ℝ) := (1+3*m*P*M^2)*ε

theorem probe_drift (hu : p.rate u = 0) (hn : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (ha : ‖A‖ ≤ 1) (hm : 0 ≤ m) (hj : ∀ i, ‖p.op i‖ ≤ M) (hp : ∑ i, p.a i ≤ P)
    (ht : ‖p.run m A-p.terminal A‖ ≤ ε)
    (h : ∀ s ∈ Set.Icc (0:ℝ) m, ∃ B, ‖B‖ ≤ 1 ∧ ‖p.run s A-B‖ ≤ ε ∧ Probe p v B M ε) :
    ‖⟪v,A u⟫_ℂ - ⟪v,p.terminal A u⟫_ℂ‖ ≤ drift m P M ε := by
  let f := fun s : ℝ => ⟪v,p.run s A u⟫_ℂ
  have hd (s) (hs : s ∈ Set.Icc (0:ℝ) m) : ‖deriv f s‖ ≤ P * (3 * M^2 * ε) := by
    obtain ⟨B,hb,hab,hk⟩ := h _ hs
    have he := hk.rate hu hn hv ((p.contractive s hs.1 A).trans ha) hb hab hj hp
    rw [show deriv f s = _ from (dark_derivative hu A v s).deriv,norm_neg,norm_mul,
      Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans he
  have hi := (convex_Icc (0:ℝ) m).norm_image_sub_le_of_norm_deriv_le
    (fun s _ => (dark_derivative hu A v s).differentiableAt) hd
    (Set.right_mem_Icc.mpr hm) (Set.left_mem_Icc.mpr hm)
  change ‖f 0 - f m‖ ≤ _ at hi
  rw [show f 0 = ⟪v,A u⟫_ℂ by simp [f,p.initial],zero_sub,norm_neg,Real.norm_eq_abs,
    abs_of_nonneg hm] at hi
  have he : ‖f m - ⟪v,p.terminal A u⟫_ℂ‖ ≤ ε := by
    dsimp only [f]
    rw [← inner_sub_right,← sub_apply]
    exact (norm_inner_le_norm ..).trans ((mul_le_of_le_one_left (norm_nonneg _) hv).trans
      (((p.run m A-p.terminal A).le_opNorm _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hn).trans ht)))
  exact (norm_sub_le_norm_sub_add_norm_sub _ (f m) _).trans
    ((add_le_add hi he).trans_eq (by unfold drift; ring))

end FCI.Cooling.Pulse
