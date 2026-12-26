module

public import FCI.Bose.Net.Flux

/-!
# The half-filling obstruction for local Hermitian tests
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Net

open Box Cooling Level Matrix
open Box.Mesh (readout readout_symmetric Link point_zero)

section
variable {L H : ℕ} {V : Submodule ℂ (Space L H)} {A : EndC L H}

def pairMean (V : Submodule ℂ (Space L H)) : EndC L H →L[ℝ] ℝ :=
  (2:ℝ)⁻¹ • ∑ i : Fin (finrank ℂ V), expectation ((stdOrthonormalBasis ℂ V) i).val

def offsetMean (V : Submodule ℂ (Space L H)) (v : Space L H) : EndC L H →L[ℝ] ℝ :=
  expectation v - ‖v‖^2 • pairMean V

theorem readout_range (ha : star A = A) (hr : finrank ℂ V = 2) (v : V) :
    let ev := (readout_symmetric ha V).eigenvalues hr
    Cooling.val A v.val ∈ Set.Icc (ev 1 * ‖v.val‖^2) (ev 0 * ‖v.val‖^2) := by
  let hs := readout_symmetric ha V
  let b := hs.eigenvectorBasis hr
  change form A.toLinearMap v.val ∈ Set.Icc (_ * ‖v‖^2) (_ * ‖v‖^2)
  rw [← form_compress V,expansion hs hr,← b.repr.norm_map v,PiLp.norm_sq_eq_of_L2,
    mul_sum,mul_sum]
  exact ⟨sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right
      (hs.eigenvalues_antitone hr (show i ≤ 1 by omega)) (sq_nonneg _)),
    sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right
      (hs.eigenvalues_antitone hr (show 0 ≤ i by omega)) (sq_nonneg _))⟩

theorem mean_range {a b : ℝ} (hr : finrank ℂ V = 2)
    (h : ∀ v : V, Cooling.val A v.val ∈ Set.Icc (a*‖v.val‖^2) (b*‖v.val‖^2)) :
    pairMean V A ∈ Set.Icc a b := by
  let B := stdOrthonormalBasis ℂ V
  have h' (i) : expectation (B i).val A ∈ Set.Icc a b := by
    have he : ‖(B i).val‖ = 1 := B.norm_eq_one _
    simpa only [he,one_pow,mul_one] using! h (B i)
  have hh := sum_le_sum (s := univ) (fun i _ => (h' i).1)
  have hi := sum_le_sum (s := univ) (fun i _ => (h' i).2)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,hr,Nat.cast_ofNat] at hh hi
  rw [pairMean,smul_apply,sum_apply,smul_eq_mul]
  unfold B at hh hi
  exact ⟨by linarith only [hh],by linarith only [hi]⟩

theorem centered {b : ℝ} (ha : star A = A) (hr : finrank ℂ V = 2)
    (hs : (readout_symmetric ha V).eigenvalues hr 0 -
      (readout_symmetric ha V).eigenvalues hr 1 ≤ b) {v : Space L H} (hv : v ∈ V) :
    |offsetMean V v A| ≤ b*‖v‖^2 := by
  have hr' := readout_range ha hr
  have hi := mean_range hr hr'
  have he := hr' ⟨v,hv⟩
  change |Cooling.val A v - ‖v‖^2 * pairMean V A| ≤ _
  rw [abs_le]
  constructor <;> linarith only [he.1,he.2,
    mul_le_mul_of_nonneg_right hi.1 (sq_nonneg ‖v‖),
    mul_le_mul_of_nonneg_right hi.2 (sq_nonneg ‖v‖),
    mul_le_mul_of_nonneg_right hs (sq_nonneg ‖v‖)]

end

variable {L H N k : ℕ} [NeZero L] [NeZero H] [NeZero k] {ε : ℝ}
    {A : EndC L H} {t : Twist}

def Carries {s u : Twist} {a : ℂ} (h : Sends L H s u a) (N : ℕ) (A : EndC L H) (ε : ℝ) :=
  Link (E := ↥(ground L H s N)) (F := ↥(ground L H u N))
    (readout (ground L H s N) A) (readout (ground L H u N) A) (advance h N) ε

theorem indistinguishable (hm : L*H = 2*N) (ha : star A = A) (he : 0 < ε)
    (hx : ∀ p : Cell k k, Carries (east t p) N A ε)
    (hy : ∀ p : Cell k k, Carries (north t p) N A ε)
    {v : Space L H} (hv : v ∈ ground L H t N) :
    |offsetMean (ground L H t N) v A| ≤ 10000*k*ε*‖v‖^2 := by
  have hw := (physical k hm t).spread
    (C := fun p => readout (ground L H (Mesh.point t p) N) A)
    (fun _ => readout_symmetric ha _) (fun _ => ground_two hm _) he hx hy
  have hu : v ∈ ground L H (Mesh.point t (0 : Cell k k)) N := by rw [point_zero]; exact hv
  simpa only [point_zero] using centered ha (ground_two hm _) hw hu


end FCI.Bose.Net
