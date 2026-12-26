module

public import FCI.Bose.Pour.Beam
public import FCI.Bank

/-!
# The periodized detector and the auxiliary contact have the same intensity up to a scalar
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Pour
open Fock Box MeasureTheory
open _root_.FCI.Frame
variable {L H n m : ℕ} {θ : Twist} {z w c : ℂ} {r R : ℝ} {ψ : Space L H}
variable {x y : Cell L H} {p : Orb (Cell L H)}

variable (t : Twist) (v : Space L H)

def reading (t : Twist) (v : Space L H) (x : Cell L H) (z : ℂ) :=
  exp (-‖z‖^2) * ‖field t v x z‖^2

def signal (t : Twist) (v : Space L H) (z : ℂ) := ∑ x, reading t v x z

theorem signal_cont : Continuous (signal t v) :=
  continuous_finsetSum _ fun x _ => (by fun_prop : Continuous fun z : ℂ => exp (-‖z‖^2)).mul
    ((field_diff t v x).continuous.norm.pow _)

theorem signal_nn (z : ℂ) : 0 ≤ signal t v z :=
  sum_nonneg fun _ _ => mul_nonneg (exp_pos _).le (sq_nonneg _)

theorem field_sum (z : ℂ) :
    ∑ x, ‖field t v x z‖^2 = exp (‖z‖^2) * signal t v z := by
  simp only [signal,reading,mul_sum,← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul]

open Canonical

def ratio := contactScale^4 / 2

theorem ratio_pos : 0 < ratio := by unfold ratio contactScale; positivity

theorem intensity (x : Cell L H) (z : ℂ) :
    mass t (includeSpin 0 v) (z+pos (loc x)) = ratio * reading t v x z := by
  have he : Bose.probe L H t (z+pos (loc x)) = multiplier 0 0 (loc x) z • wave t x z := by
    simp only [Bose.probe,wave,Bose.row,assay_centre,beam,smul_sum,smul_smul]
  have hp : diagonalPair t v (z+pos (loc x)) =
      (multiplier 0 0 (loc x) z)^2 • field t v x z := by
    simp only [diagonalPair,he,LinearMap.smul_apply,map_smul,smul_smul,sq,field,click,
      LinearMap.comp_apply]
  have hc : 0 ≤ contactScale := by unfold contactScale; positivity
  rw [mass,spinHit_eq,spin_norm,spinHit_scale,hp,norm_smul,norm_smul,norm_smul,norm_pow,
    norm_pow,norm_multiplier,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (env_pos _),Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc,
    envelopeAt,norm_small,reading,ratio]
  have ht : |Canonical.coeff|^2 = 1/2 := by rw [sq_abs,coeff_sq]
  have hu : exp (-(‖z+pos (loc x)‖^2/2)/2)^4 *
      exp (‖z+pos (loc x)‖^2/4-‖z‖^2/4)^4 = exp (-‖z‖^2) := by
    rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← exp_add]
    congr 1
    push_cast; ring
  rw [mul_pow,ht,← hu]
  ring

variable [NeZero L] [NeZero H]

theorem reading_shift (x : Cell L H) (s : Site) (z : ℂ) :
    reading t v x (z+pos s) = reading t v (land x s) z := by
  obtain ⟨j,hj⟩ := arise x s
  have he : z+pos s+pos (loc x) = z+pos (loc (land x s)) + periods (2*L) H j := by
    rw [periods_pos,← pos_turn,add_assoc,← pos_add,add_assoc,← pos_add,land,hj,add_comm s]
  apply mul_left_cancel₀ ratio_pos.ne'
  rw [← intensity,← intensity,he,mass_move]

theorem signal_shift (s : Site) (z : ℂ) : signal t v (z+pos s) = signal t v z := by
  simp_rw [signal,reading_shift]
  exact land_sum _ (fun x => reading t v x z)

theorem signal_max :
    ∃ z ∈ Frame.tile 2 1 0, ∀ w, signal t v w ≤ signal t v z := by
  have hn : (Frame.tile 2 1 0).Nonempty :=
    ⟨0,mem_tile.mpr ⟨⟨le_rfl,le_add_of_nonneg_right (width_pos 2).le⟩,
      ⟨le_rfl,le_add_of_nonneg_right (height_pos 1).le⟩⟩⟩
  obtain ⟨z,hz,hm⟩ := (compact_tile ..).exists_isMaxOn hn (signal_cont t v).continuousOn
  refine ⟨z,hz,fun w => ?_⟩
  obtain ⟨s,hs⟩ := cover_tile 2 1 0 w
  rw [zero_add] at hs
  have h := hm (shift_back hs)
  have he := signal_shift t v s (w-Z (turn 2 1 s))
  rw [show pos s = Z (turn 2 1 s) by simp [pos,turn,wide],sub_add_cancel] at he
  exact he.le.trans h

end FCI.Bose.Pour
