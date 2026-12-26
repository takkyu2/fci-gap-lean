module

public import FCI.Bose.Spin.LocalBand
public import FCI.TraceBand

/-!
# Splitting from centered interaction terms and the conserved spectral plane
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Box Fock Cooling Screen Flow
open Flow.Resolution

section
variable {L H N : ℕ} [NeZero L] [NeZero H] {K μ δ r M j a ε η s m b ρ : ℝ}
  {A B W : EndC L H} {T : Submodule ℂ (Space L H)} {x : Cell L H} {t : Twist}
  {hr : 0 < r} {w : Filtering.Window δ}

omit [NeZero L] [NeZero H] in
def centerMap (T : Submodule ℂ (Space L H)) : EndC L H →ₗ[ℂ] EndC L H where
  toFun := centeredPart T
  map_add' A B := by
    have he := centered_difference (V := T) (A+B) B
    rw [add_sub_cancel_right] at he
    exact sub_eq_iff_eq_add.mp he
  map_smul' z A := centeredPart_smul T A z

open Radius

theorem Blind.piece (h : Blind T m ε) (ht : T ≤ chargeSpace L H N) (hd : finrank ℂ T = 2)
    (he : 0 ≤ ε) (ha : Series (Scale.linear L H hr) x M A) :
    ‖centerMap T A‖ ≤ (2*ε + 2*exp (-(4*r)*m))*M := by
  induction ha with
  | @atom R B hR hb =>
    change ‖centeredPart T B‖ ≤ _
    by_cases h' : R ≤ m
    · have hB : Supported (sites (inside x m)) 0 B := hb.mono (sites_mono (inside_mono h' x))
      exact (h.charged_norm ht he (Submodule.subset_span ⟨0,hB⟩)).trans
        (mul_le_mul (le_add_of_nonneg_right (by positivity))
          (le_mul_of_one_le_right (norm_nonneg _) (one_le_exp_iff.mpr (by positivity)))
          (norm_nonneg _) (by positivity))
    have hz : 1 ≤ exp (-(4*r)*m)*exp (4*r*R) := by
      rw [← exp_add,one_le_exp_iff,neg_mul]
      rw [add_comm,← sub_eq_add_neg]
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (not_le.mp h').le (by positivity))
    apply (centered_norm hd B).trans
    rw [add_mul]
    apply le_add_of_nonneg_of_le (by positivity)
    exact (le_mul_of_one_le_right (by positivity : 0 ≤ 2*‖B‖) hz).trans_eq (by ring)
  | plus _ _ hi hj =>
    rw [map_add,mul_add]
    exact (norm_add_le ..).trans (add_le_add hi hj)
  | mono _ hn hi => exact hi.trans (mul_le_mul_of_nonneg_left hn (by positivity))

theorem LocalBand.energy (h : LocalBand N hr M δ η m ε A T) (he : 0 ≤ ε) :
    ‖centeredPart T A‖ ≤ L*(H:ℝ)*((2*ε+2*exp (-(4*r)*m))*M) := by
  obtain ⟨F,hf,hA⟩ := h.localSum
  change ‖centerMap T A‖ ≤ _
  rw [← hA,map_sum]
  refine (norm_sum_le ..).trans ((sum_le_sum (s := univ) (fun x _ =>
    h.test.piece h.sector h.rank he (hf x))).trans_eq ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]
  simp [Cell]
end

section
variable {L H N : ℕ} [NeZero L] [NeZero H] {K μ δ r M j a ε η s m b ρ : ℝ}
  {A B W : EndC L H} {T : Submodule ℂ (Space L H)} {x : Cell L H} {t : Twist}
  {hr : 0 < r} {w : Filtering.Window δ}

omit [NeZero L] [NeZero H]

theorem trace_band {c d : ℝ} (h : Gap T A c η δ) (ht : finrank ℂ T = 2)
    (hd : ‖centeredPart T A‖ ≤ d) :
    Band T (centered A (Net.pairMean T A)) d (δ/2) := by
  let u := Net.pairMean T A
  let B := centered A u
  have hb : star B = B := Flow.centered_self h.self _
  have hi : Stable T B := by
    intro v hv
    rw [show B = A - (u:ℂ) • 1 from rfl,sub_apply,smul_apply,one_apply_eq_self]
    exact T.sub_mem (h.stable _ hv) (T.smul_mem _ hv)
  have hm : u ∈ Set.Icc (c-η) (c+η) := by
    apply Net.mean_range ht
    intro v
    have hx := h.band.lower v.val
    have hy := h.band.upper _ v.property
    rw [centered_val] at hx hy
    constructor <;> linarith only [hx,hy]
  have ho (v) (hv : v ∈ Tᗮ) : δ/2*‖v‖^2 ≤ Cooling.val B v := by
    have hx := h.band.outside _ hv
    have hy : u ≤ c + δ/2 := by linarith only [hm.2,h.thin,h.positive]
    unfold B
    rw [centered_val] at hx ⊢
    linarith only [hx,mul_le_mul_of_nonneg_right hy (sq_nonneg ‖v‖)]
  have ht' (v) (hv : v ∈ T) : |Cooling.val B v| ≤ d*‖v‖^2 := by
    have he := (val_bound (centeredPart T A) v).trans (mul_le_mul_of_nonneg_right hd (sq_nonneg _))
    rw [centeredPart_form,Submodule.starProjection_eq_self_iff.mpr hv,Net.offsetMean,sub_apply,
      smul_apply,smul_eq_mul,mul_comm] at he
    unfold B
    rw [centered_val]
    exact he
  refine ⟨hb,fun v => ?_,fun v hv => (abs_le.mp (ht' v hv)).2,ho⟩
  have hn := (norm_nonneg _).trans hd
  have hl := (abs_le.mp (ht' _ (T.starProjection_apply_mem v))).1
  have he := ho _ (Tᗮ.starProjection_apply_mem v)
  change _ ≤ Cooling.val B v
  rw [split_form hi hb]
  rw [neg_mul]
  exact (neg_le_neg (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (T.norm_starProjection_apply_le v) 2) hn)).trans
    (hl.trans (le_add_of_nonneg_right ((mul_nonneg (half_pos h.positive).le (sq_nonneg _)).trans he)))
end

end FCI.Bose.Spin
