module

public import FCI.Bose.Spin.Weak

/-!
# Amplifying coarse agreement on a macroscopic disk
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Cooling Box Screen Fock Flow Flow.Resolution MeasureTheory Metric Radius Filtering

section
variable {L H : ℕ} [NeZero L] [NeZero H] {r V M N R D δ ν κ a b m ρ : ℝ}
    {x y : Cell L H} {A B K : EndC L H} {T : Submodule ℂ (Space L H)}


omit [NeZero L] [NeZero H] in
theorem deviation_block (hr : finrank ℂ T = 2) (ha : ‖block T A a‖ ≤ b)
    {v : Space L H} (hv : v ∈ T) : |Net.offsetMean T v A| ≤ 2*b*‖v‖^2 := by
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
  have hh := Net.mean_range hr (fun w => he w w.property)
  have hl := he v hv
  change |Cooling.val A v - ‖v‖^2 * Net.pairMean T A| ≤ _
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
        Distributed (Scale.linear L H hr) M K → Gap T K c η δ → finrank ℂ T = 2 →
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
  obtain ⟨z,hz⟩ := (hc x).amplify (show 0 < finrank ℂ T by rw [ht]; decide) hg hA.self hA.norm n he
  exact deviation_block ht (hz.trans hn') hv
end

section
variable {L H : ℕ} [NeZero L] [NeZero H] {r V M N R D δ ν κ a b m ρ : ℝ}
    {x y : Cell L H} {A B K : EndC L H} {T : Submodule ℂ (Space L H)}


variable {U : EndC L H} {v : Space L H}

omit [NeZero L] [NeZero H] in
theorem unit_center (hv : v ∈ T) (hn : ‖v‖ = 1) (A : EndC L H) :
    |Cooling.val A v - Net.pairMean T A| ≤ ‖centeredPart T A‖ := by
  have he := val_bound (centeredPart T A) v
  rw [centeredPart_form,Submodule.starProjection_eq_self_iff.mpr hv,
    Net.offsetMean,sub_apply,smul_apply,smul_eq_mul,hn,one_pow,mul_one,one_mul] at he
  exact he

theorem Coarse.transport (hu : U ∈ unitary (EndC L H))
    (hp : ∀ (x : Cell L H) (B : EndC L H), B ∈ spinSpace (sites (inside x R)) →
      ‖centeredPart T B‖ ≤ (1/32:ℝ)*‖B‖)
    (h : ∀ (x : Cell L H) (A : EndC L H),
      Supported (sites (inside x m)) 0 A → ‖A‖ ≤ 1 →
      error (Supported.space (sites (inside x R)) 0) (Flow.pull U A) ≤ 1/32) :
    Coarse (carried U T) m := by
  intro x A ha hn
  obtain ⟨B,hb,he⟩ := nearest (Supported.space (sites (inside x R)) 0) (Flow.pull U A)
  have hh := h x A ha hn
  rw [he] at hh
  have hB : ‖B‖ ≤ 2 := by
    have hi := norm_le_norm_sub_add B (Flow.pull U A)
    rw [norm_sub_rev] at hi
    linarith only [hi,hh,pull_norm hu A,hn]
  have hl := (hp x B (Submodule.subset_span ⟨0,hb⟩)).trans
    (mul_le_mul_of_nonneg_left hB (by norm_num))
  have value (v : T) (hv : ‖U v.val‖ = 1) :
      |Cooling.val A (U v.val) - Net.pairMean T B| ≤ 1/8 := by
    rw [← pull_val]
    have hv' : ‖v.val‖ = 1 := (unit_vec hu _).symm.trans hv
    have he' := val_bound (Flow.pull U A - B) v.val
    rw [val_sub,hv',one_pow,mul_one] at he'
    have hi := unit_center v.property hv' B
    exact (abs_sub_le _ (Cooling.val B v.val) _).trans (by linarith)
  rintro _ ⟨v,rfl⟩ hv _ ⟨w,rfl⟩ hw
  change Cooling.val A (U v.val) - Cooling.val A (U w.val) ≤ _
  linarith only [(abs_le.mp (value v hv)).2,(abs_le.mp (value w hw)).1]
end

section
variable {L H : ℕ} [NeZero L] [NeZero H] {r V M N R D δ ν κ a b m ρ : ℝ}
    {x y : Cell L H} {A B K : EndC L H} {T : Submodule ℂ (Space L H)}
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
  have hM : 0 ≤ Radius.factor w r * packing ν :=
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
end

end FCI.Bose.Spin
