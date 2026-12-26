module

public import FCI.KernelRelative

/-!
# Strictly supported shells for the hole-sector test
-/

@[expose] public section
noncomputable section
open Real Finset Filter Topology
namespace FCI.Box
open Fock Cooling Screen

theorem attenuation_tends {ν : ℝ} (h : 0 < ν) :
    Tendsto (fun n : ℕ => attenuation ν n) atTop (𝓝 0) :=
  tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.mpr h))

variable {L H : ℕ} [NeZero L] [NeZero H] {x : Cell L H} {d : ℤ}
    {A : EndC L H} {ν l M : ℝ}

theorem SqrtTail.shells (h : SqrtTail x d ν l M A) :
    ∃ Y : ℕ → EndC L H, Y 0 = 0 ∧ Tendsto Y atTop (𝓝 A) ∧
      ∀ n : ℕ, Supported (sites (inside x ((l+1+n)^2))) d (Y (n+1)-Y n) ∧
        ‖Y (n+1)-Y n‖ ≤ 2*M*attenuation ν n := by
  let S (n : ℕ) := sites (inside x ((l+(n:ℝ))^2))
  have ha (n : ℕ) : ∃ Y, Supported (S n) d Y ∧
      ‖A-Y‖ ≤ M * attenuation ν n ∧ (n = 0 → Y = 0) := by
    by_cases hn : n = 0
    · subst n
      exact ⟨0,Supported.zero ..,by simpa [attenuation] using h.norm,fun _ => rfl⟩
    obtain ⟨Y,hy,he⟩ := h.approx (l+n) (by simp)
    rw [add_sub_cancel_left] at he
    exact ⟨Y,hy,he,fun he => (hn he).elim⟩
  choose Y hy he hz using ha
  refine ⟨Y,hz 0 rfl,tendsto_iff_norm_sub_tendsto_zero.mpr ?_,fun n => ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using (attenuation_tends h.pos).const_mul M)
      (fun _ => norm_nonneg _) (fun n => ?_)
    rw [norm_sub_rev]
    exact he n
  · rw [show l+1+n = l+↑(n+1:ℕ) by push_cast; ring]
    refine ⟨(hy (n+1)).sub ((hy n).mono (sites_mono (inside_mono (pow_le_pow_left₀
      (by linarith [h.one, Nat.cast_nonneg (α := ℝ) n]) (by simp) _) x))),?_⟩
    have hh := norm_sub_le_norm_sub_add_norm_sub (Y (n+1)) A (Y n)
    rw [norm_sub_rev (Y (n+1)) A] at hh
    have hi := (he (n+1)).trans (mul_le_mul_of_nonneg_left
      (attenuation_mono h.pos.le (show (n:ℝ) ≤ ↑(n+1:ℕ) by simp)) h.nn)
    linarith only [hi,hh,he n]

theorem SqrtTail.global (h : SqrtTail x d ν l M A) : Supported univ d A := by
  obtain ⟨Y,hz,ht,hs⟩ := h.shells
  refine (Supported.closed _ d).mem_of_tendsto ht (Eventually.of_forall fun n => ?_)
  change Supported univ d (Y n)
  rw [← sub_zero (Y n),← hz,← sum_range_sub]
  exact Supported.sum (fun i _ => (hs i).1.mono (subset_univ _))

end FCI.Box
