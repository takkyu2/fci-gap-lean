module

public import FCI.MeanScale
public import FCI.Blind

/-!
# Exponentially accurate local measurements from a fixed contrast threshold
-/

@[expose] public section
noncomputable section
open Real Finset Module MeasureTheory Filter Topology
namespace FCI.Radius
open Cooling Box Screen Fock Flow Flow.Resolution

variable {L H : ℕ} [NeZero L] [NeZero H] {r V M N R D δ ν κ a b m ρ : ℝ}
    {x y : Cell L H} {A B K : EndC L H} {T : Submodule ℂ (Space L H)}


omit [NeZero L] [NeZero H] in
theorem deviation_block (hr : finrank ℂ T = 3) (ha : ‖block T A a‖ ≤ b)
    {v : Space L H} (hv : v ∈ T) : |deviation T v A| ≤ 2*b*‖v‖^2 := by
  have he (v) (hv : v ∈ T) : Cooling.val A v ∈ Set.Icc ((a-b)*‖v‖^2) ((a+b)*‖v‖^2) := by
    have hi := (val_bound (block T A a) v).trans (mul_le_mul_of_nonneg_right ha (sq_nonneg _))
    have hh : Cooling.val (T.starProjection * A * T.starProjection) v = Cooling.val A v := by
      rw [Cooling.val,Cooling.val,mul_apply_eq_comp,mul_apply_eq_comp,
        ← T.inner_starProjection_left_eq_right,Submodule.starProjection_eq_self_iff.mpr hv]
    have hz : Cooling.val T.starProjection v = ‖v‖^2 := by
      rw [Cooling.val,Submodule.starProjection_eq_self_iff.mpr hv]
      exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
    rw [block,val_sub,val_smul,hh,hz,abs_le] at hi
    constructor <;> linarith only [hi.1,hi.2]
  have hh := Mesh.mean_range hr (fun w => he w w.property)
  have hl := he v hv
  change |Cooling.val A v - ‖v‖^2 * thirdMean T A| ≤ _
  rw [abs_le]
  constructor <;> linarith only [hl.1,hl.2,
    mul_le_mul_of_nonneg_right hh.1 (sq_nonneg ‖v‖),
    mul_le_mul_of_nonneg_right hh.2 (sq_nonneg ‖v‖)]

def Coarse (T : Submodule ℂ (Space L H)) (m : ℝ) :=
  ∀ x : Cell L H, Weak T (sites (inside x m))

theorem amplify_disk (hr : 0 < r) (hd : 0 < δ) (hm : 0 ≤ M) (hρ : 0 < ρ) :
    ∃ a > 0, ∀ᶠ m : ℝ in atTop,
      ∀ {L H : ℕ} [NeZero L] [NeZero H] {T : Submodule ℂ (Space L H)}
        {K : EndC L H} {c η : ℝ},
        Distributed (Scale.linear L H hr) M K → Gap T K c η δ → finrank ℂ T = 3 →
        Coarse T (ρ*m) → Blind T (ρ/16*m) (2*exp (-a*m)) := by
  obtain ⟨a,ha,h₁⟩ := mean_scale hr hd hm hρ (volumeSum (r/2))
  refine ⟨a,ha,?_⟩
  filter_upwards [h₁,eventually_ge_atTop (1/(ρ/16))] with m h₀ h₂
  obtain ⟨n,hn,hn'⟩ := h₀
  have hl := (div_le_iff₀' (show 0 < ρ/16 by positivity)).mp h₂
  intro L H _ _ T K c η hK hg ht hc
  apply blind_of_unit hl
  intro x A hA v hv
  have hs : Series (Scale.linear L H hr) x (exp (4*r*(ρ/16*m))) A :=
    (Series.atom (x := x) (d := Scale.linear L H hr) (R := ρ/16*m)
      (zero_le_one.trans hl) hA.localOp).mono (mul_le_of_le_one_left (exp_pos _).le hA.norm)
  have he := (hK.smoothen_error hm hg.self hd hs n (ρ*m)).trans hn
  obtain ⟨z,hz⟩ := (hc x).amplify (show 0 < finrank ℂ T by rw [ht]; decide) hg hA.symm hA.norm n he
  exact deviation_block ht (hz.trans hn') hv

end FCI.Radius
