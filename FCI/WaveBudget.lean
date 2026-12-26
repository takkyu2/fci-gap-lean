module

public import FCI.WindingSum

/-!
# A common Fourier bound on compact sets of Bargmann coordinates
-/

@[expose] public section
noncomputable section
open Real
namespace FCI.Harmonic
open Box _root_.FCI.Frame

def orbitalAtom (i : Fin 2) (w : ℂ) (z : Site) :=
  (parity z:ℂ) * Complex.exp (expo (Z z) w) * orb i (w-Z z)

theorem orbital_series (i : Fin 2) (w : ℂ) (t : Twist) :
    HasSum (fun z => character z t * orbitalAtom i w z) (theta i t.1 t.2 w) := by
  have he (z : Site) : character z t * orbitalAtom i w z = part i t.1 t.2 z w := by
    rw [character,linear_apply,orbitalAtom,part,Frame.wave,phase]
    ring
  simp_rw [he]
  exact (part_sum _ _ _ _).hasSum

theorem orbital_bound (i : Fin 2) (w : ℂ) (z : Site) :
    ‖orbitalAtom i w z‖ ≤ rho z * envelope ‖w‖ := by
  have he : orbitalAtom i w z = part i 0 0 z w := by
    simp [orbitalAtom,part,Frame.wave,phase]
  rw [he]
  exact part_bound i _ _ _ _

theorem rho_exp : Summable (fun z => weight (1/160) z * rho z) := by
  apply ((volumeSum_finite (by norm_num : (0:ℝ) < 1/160)).mul_left
    (exp (1/160))).of_nonneg_of_le
    (fun _ => mul_nonneg (weight_pos _ _).le (exp_pos _).le)
  intro z
  change exp (1/160 * radius z) * exp (-‖Z z‖^2/80) ≤ exp (1/160) * exp (-(1/160) * ‖Z z‖)
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith [radius_aux z,sq_nonneg (‖Z z‖-1),sq_nonneg ‖Z z‖]

def amplitude (R : ℝ) :=
  (∑' z, weight (1/160) z * rho z) * envelope R

theorem theta_budget {r R : ℝ} (hr : r ≤ 1/160) {w : ℂ} (hw : ‖w‖ ≤ R) (i : Fin 2) :
    Budget r (amplitude R) (fun t => theta i t.1 t.2 w) := by
  have he : envelope ‖w‖ ≤ envelope R := by
    unfold envelope
    gcongr
  have hb (z : Site) : cost r (orbitalAtom i w) z ≤ weight (1/160) z * rho z * envelope R := by
    apply (cost_mono hr _ _).trans
    rw [cost,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((orbital_bound _ _ _).trans
      (mul_le_mul_of_nonneg_left he (exp_pos _).le)) (weight_pos _ _).le
  have hs := (rho_exp.mul_right _).of_nonneg_of_le (cost_nn _ _) hb
  refine ⟨orbitalAtom i w,⟨hs,orbital_series i w⟩,?_⟩
  rw [amplitude,← tsum_mul_right]
  exact hs.tsum_le_tsum hb (rho_exp.mul_right _)

theorem common_rate :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1/160 ∧
      Budget r (1000/934) (fun t => (F t.1 t.2:ℂ)⁻¹) ∧
      (∀ i j, Local r (fun t => P t.1 t.2 i j)) := by
  obtain ⟨s,hs,_,⟨a,ha,hC⟩,_⟩ := inverse_budget
  obtain ⟨u,hu,_,hp,_⟩ := symbol_local
  let r := min (1/160) (min s u)
  have hl : r ≤ s := (min_le_right _ _).trans (min_le_left _ _)
  have hk : r ≤ u := (min_le_right _ _).trans (min_le_right _ _)
  have ht := ha.lower hl
  refine ⟨r,by unfold r; positivity,min_le_left _ _,⟨a,ht,
    (ht.finite.tsum_le_tsum (cost_mono hl _) ha.finite).trans hC⟩,fun i j => ?_⟩
  obtain ⟨b,hb⟩ := hp i j
  exact ⟨_,hb.lower hk⟩

end FCI.Harmonic
