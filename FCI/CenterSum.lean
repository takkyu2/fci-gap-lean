module

public import FCI.LocalBand

/-!
# The trace-free part of a sum of interactions in a narrow band
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
namespace FCI.Box
open Cooling Fock Screen Flow Flow.Resolution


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

theorem Blind.piece (h : Blind T m ε) (ht : T ≤ chargeSpace L H N) (hd : finrank ℂ T = 3)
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

end FCI.Box
