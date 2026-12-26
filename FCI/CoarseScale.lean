module

public import FCI.CoarseTest
public import FCI.PathInteraction

/-!
# Fixed accuracy on linearly growing disks under a stretched exponential flow
-/

@[expose] public section
noncomputable section
open Real Finset Module MeasureTheory Filter Topology
namespace FCI.Radius
open Cooling Box Screen Fock Flow Flow.Resolution

variable {L H : ℕ} [NeZero L] [NeZero H] {r V M N R D δ ν κ a b m ρ : ℝ}
    {x y : Cell L H} {A B K : EndC L H} {T : Submodule ℂ (Space L H)}


theorem coarse_limit (hr : 0 < r) (hm : 0 ≤ M) (hV : 0 ≤ V) :
    ∀ᶠ z : ℝ in atTop, ∀ s ∈ Set.Icc (0:ℝ) 1,
      exp (4*r*(z/16))*V*exp ((speed V M+1)*s-(r/2)*z) ≤ 1/32 := by
  have he : Tendsto (fun z : ℝ => V * exp (speed V M+1) * exp (-(r/4)*z))
      atTop (𝓝 0) := by
    simpa using (tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
      (show -(r/4) < 0 by linarith))).const_mul (V * exp (speed V M+1))
  filter_upwards [he.eventually (ge_mem_nhds (show (0:ℝ) < 1/32 by norm_num))] with z hz
  intro s hs
  refine le_trans ?_ hz
  rw [mul_comm (exp _),mul_assoc,← exp_add,mul_assoc V (exp (speed V M+1)),← exp_add]
  apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) hV
  linarith only [mul_le_of_le_one_right (velocity_pos V hm).le hs.2]

open Filtering

theorem coarse_path (w : Window δ) (hr : 0 < r) (hm : 0 ≤ M) (hρ : 0 < ρ) :
    ∀ᶠ m : ℝ in atTop, ∀ {L H : ℕ} [NeZero L] [NeZero H] {K A : EndC L H}
      {s N : ℝ} (_h : Path hr M N K A), s ∈ Set.Icc (0:ℝ) 1 →
      ∀ (x : Cell L H) (B : EndC L H), Supported (sites (inside x (ρ/256*m))) 0 B →
        ‖B‖ ≤ 1 → error (Supported.space (sites (inside x (ρ*m))) 0) (Flow.pull (track w K A s) B)
          ≤ 1/32 := by
  let ν := rate w.κ r M
  have hv : 0 < ν := rate_pos w hr hm
  have hu : 0 < ν/8 := by positivity
  have hM : 0 ≤ factor w r * packing ν :=
    mul_nonneg (factor_nn w r) (packing_pos hv).le
  have hz : Tendsto (fun m : ℝ => √(ρ*m)) atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_id.const_mul_atTop hρ)
  filter_upwards [hz.eventually (coarse_limit hu hM (rootVolume_nn (ν/8/2) 0)),
    eventually_ge_atTop (0:ℝ)] with m hi hm'
  intro L H _ _ K A s N h hs x B hb hn
  let z := √(ρ*m)
  have hz0 : 0 ≤ z := sqrt_nonneg _
  have hsq : z^2 = ρ*m := sq_sqrt (by positivity)
  have he : (z/16)^2 = ρ/256*m := by rw [div_pow,hsq]; ring
  have ha : Series (Scale.rooted L H hu) x (exp (4*(ν/8)*(z/16))) B := by
    have hx : Supported (sites ((Scale.rooted L H hu).region x (z/16))) 0 B := by
      rwa [root_region hu (by positivity),he]
    exact (Series.atom (d := Scale.rooted L H hu) (x := x) (R := z/16)
      (by positivity) hx).mono (mul_le_of_le_one_left (exp_pos _).le hn)
  have hj := pull_error (drive_driven w h.hk h.hw) hM hs.1
    (fun u h' => h.skew_local w ⟨h'.1,h'.2.trans hs.2⟩) ha z
  rw [root_region hu hz0,hsq] at hj
  exact hj.trans (hi s hs)

end FCI.Radius
