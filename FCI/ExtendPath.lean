module

public import FCI.FlowFloor
public import FCI.PulseBound

/-!
# Continuation without assuming a gap on the perturbed path
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Flow
open Cooling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {A B H K U : Obs E} {s t : ℝ}

open Filtering
variable {Δ η : ℝ} {V : Submodule ℂ E} {W : Obs E} {u : E}

theorem propagate {P : ℝ → Prop} {r : ℝ} (hr : 0 < r) (h0 : P 0)
    (step : ∀ t ∈ Set.Icc (0:ℝ) 1, (∀ s ∈ Set.Icc 0 t, P s) →
      ∀ s ∈ Set.Icc t (t+r), s ≤ 1 → P s) : ∀ t ∈ Set.Icc (0:ℝ) 1, P t := by
  have he (n : ℕ) : ∀ t ∈ Set.Icc (0:ℝ) 1, t ≤ n*r → P t := by
    induction n with
    | zero =>
      intro t ht h
      rw [Nat.cast_zero,zero_mul] at h
      exact (le_antisymm ht.1 h) ▸ h0
    | succ n ih =>
      intro t ht h
      rw [Nat.cast_succ,add_mul,one_mul] at h
      rcases le_total t (n*r) with he|he
      · exact ih t ht he
      apply step (n*r) ⟨by positivity,he.trans ht.2⟩ _ t ⟨he,h⟩ ht.2
      exact fun s hs => ih s ⟨hs.1,hs.2.trans (he.trans ht.2)⟩ hs.2
  intro t ht
  obtain ⟨n,hn⟩ := exists_nat_gt (t/r)
  exact he n t ht ((div_lt_iff₀ hr).mp hn).le

omit [FiniteDimensional ℂ E] in
theorem Separated.move (hg : Separated V (5*Δ/4) H) (hk : ‖K-H‖ ≤ Δ/8) :
    Separated V Δ K := by
  intro v hv hn w hw hm
  have ha (x : E) (hx : ‖x‖ = 1) : |Cooling.val K x - Cooling.val H x| ≤ Δ/8 := by
    have he := val_bound (K-H) x
    rw [val_sub,hx,one_pow,mul_one] at he
    exact he.trans hk
  linarith only [hg v hv hn w hw hm,(abs_le.mp (ha v hn)).2,(abs_le.mp (ha w hm)).1]

variable (b : Window Δ) (h : Floor V Δ H) (w : star W = W)
include h w

theorem Floor.lipschitz (t s : ℝ) :
    ‖rotate b H W t - rotate b H W s‖ ≤ ‖W‖*b.mass*|t-s| := by
  have he (r) (_ : r ∈ Set.uIcc s t) : ‖piece b H W r W‖ ≤ ‖W‖*b.mass := by
    rw [piece_eq b h.self w]
    exact (orbit_mass b (rotate_self b h.self w r) _).trans
      (mul_le_mul_of_nonneg_right (pull_norm (track_unit b h.self w r) W) b.mass_nn)
  simpa only [Real.norm_eq_abs] using
    (convex_uIcc (𝕜 := ℝ) s t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r _ => (rotate_deriv b h.self w h.pos r).hasDerivWithinAt) he
        Set.left_mem_uIcc Set.right_mem_uIcc

theorem Floor.continue_path (hu : u ∈ V) (he : 0 ≤ η) (hl : η ≤ Δ/8)
    (hy : ∀ t ∈ Set.Icc (0:ℝ) 1, Segment b V H W t → RelativeTo u H (piece b H W t W) η) :
    ∀ t ∈ Set.Icc (0:ℝ) 1, Stable V (rotate b H W t) ∧
      (∀ A, Stable V (piece b H W t A)) ∧ Near H (rotate b H W t) (Cooling.val (rotate b H W t) u) η := by
  have improve (t) (ht : t ∈ Set.Icc (0:ℝ) 1) (hg : Segment b V H W t) :=
    h.integrate b w hu ht he (fun s hs => hy s ⟨hs.1,hs.2.trans ht.2⟩
      (fun r hr => hg r ⟨hr.1,hr.2.trans hs.2⟩))
  have hb := b.mass_nn
  let r := Δ/8/(‖W‖*b.mass+1)
  have hp := h.pos
  have hr : 0 < r := by unfold r; positivity
  have hg : Segment b V H W 1 := by
    apply propagate (P := fun s => Separated V Δ (rotate b H W s)) hr
    · rw [rotate_init b h.self w]
      exact h.initial
    intro t ht hi s hs _
    apply (h.improved (improve t ht hi) hl).move
    refine (h.lipschitz b w s t).trans ?_
    rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
    refine (mul_le_mul_of_nonneg_left
      (show s-t ≤ r by linarith only [hs.2]) (by positivity)).trans ?_
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hr.le).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  intro t ht
  have hi : Segment b V H W t := fun r hr => hg r ⟨hr.1,hr.2.trans ht.2⟩
  exact ⟨rotate_stable b h.pos h.self w h.stable ht.1
    (fun s hs => hi s (Set.Ico_subset_Icc_self hs)),
    piece_stable b h.pos h.self w h.stable ht.1 hi,improve t ht hi⟩

end FCI.Flow
