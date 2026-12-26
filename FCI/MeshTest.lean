module

public import FCI.FlatMesh

/-!
# Compressing a test to its equal-weight expectation
-/

@[expose] public section
noncomputable section
open Module Matrix Finset
namespace FCI.Box.Mesh
open Cooling Level

variable {L H : ℕ} {V : Submodule ℂ (Space L H)} {A : EndC L H}

abbrev readout (V : Submodule ℂ (Space L H)) (A : EndC L H) : Module.End ℂ V := compress V A.toLinearMap

theorem readout_symmetric (ha : star A = A) (V : Submodule ℂ (Space L H)) :
    LinearMap.IsSymmetric (𝕜 := ℂ) (E := ↥V) (readout V A) :=
  compress_symm V (symmetric_of_star ha)

theorem readout_range (ha : star A = A) (hr : finrank ℂ V = 3) (v : V) :
    let ev := (readout_symmetric ha V).eigenvalues hr
    Cooling.val A v.val ∈ Set.Icc (ev 2 * ‖v.val‖^2) (ev 0 * ‖v.val‖^2) := by
  let hs := readout_symmetric ha V
  let b := hs.eigenvectorBasis hr
  change form A.toLinearMap v.val ∈ Set.Icc (_ * ‖v‖^2) (_ * ‖v‖^2)
  rw [← form_compress V,expansion hs hr,← b.repr.norm_map v,PiLp.norm_sq_eq_of_L2,
    mul_sum,mul_sum]
  exact ⟨sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right
      (hs.eigenvalues_antitone hr (show i ≤ 2 by omega)) (sq_nonneg _)),
    sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right
      (hs.eigenvalues_antitone hr (show 0 ≤ i by omega)) (sq_nonneg _))⟩

theorem mean_range {a b : ℝ} (hr : finrank ℂ V = 3)
    (h : ∀ v : V, Cooling.val A v.val ∈ Set.Icc (a*‖v.val‖^2) (b*‖v.val‖^2)) :
    thirdMean V A ∈ Set.Icc a b := by
  let B := stdOrthonormalBasis ℂ V
  have h' (i) : expectation (B i).val A ∈ Set.Icc a b := by
    have he : ‖(B i).val‖ = 1 := B.norm_eq_one _
    simpa only [he,one_pow,mul_one] using! h (B i)
  have hh := sum_le_sum (s := univ) (fun i _ => (h' i).1)
  have hi := sum_le_sum (s := univ) (fun i _ => (h' i).2)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,hr,Nat.cast_ofNat] at hh hi
  rw [thirdMean,smul_apply,sum_apply,smul_eq_mul]
  unfold B at hh hi
  exact ⟨by linarith only [hh],by linarith only [hi]⟩

theorem centered {b : ℝ} (ha : star A = A) (hr : finrank ℂ V = 3)
    (hs : (readout_symmetric ha V).eigenvalues hr 0 -
      (readout_symmetric ha V).eigenvalues hr 2 ≤ b) {v : Space L H} (hv : v ∈ V) :
    |deviation V v A| ≤ b*‖v‖^2 := by
  have hr' := readout_range ha hr
  have hi := mean_range hr hr'
  have he := hr' ⟨v,hv⟩
  change |Cooling.val A v - ‖v‖^2 * thirdMean V A| ≤ _
  rw [abs_le]
  constructor <;> linarith only [he.1,he.2,
    mul_le_mul_of_nonneg_right hi.1 (sq_nonneg ‖v‖),
    mul_le_mul_of_nonneg_right hi.2 (sq_nonneg ‖v‖),
    mul_le_mul_of_nonneg_right hs (sq_nonneg ‖v‖)]

end FCI.Box.Mesh
