module

public import FCI.LocalJets

/-!
# The total detection rate is periodic on one cell
-/

@[expose] public section
noncomputable section
open Real Finset
namespace FCI.Box
open _root_.FCI.Frame Fock

variable {L H : ℕ}

def reading (b : Scan) (t : Twist) (v : Space L H) (x : Cell L H) (z : ℂ) :=
  exp (-(b.p:ℝ)*‖z‖^2) * ‖probe b t v x z‖^2

def signal (b : Scan) (t : Twist) (v : Space L H) (z : ℂ) :=
  ∑ x, reading b t v x z

variable (b : Scan) (t : Twist) (v : Space L H)

theorem reading_cont (x : Cell L H) : Continuous (reading b t v x) :=
  (by unfold reading; have h := (probe_diff t x b v).continuous; fun_prop)

theorem signal_cont : Continuous (signal b t v) :=
  continuous_finsetSum _ fun x _ => reading_cont b t v x

theorem reading_nn (x : Cell L H) (z : ℂ) : 0 ≤ reading b t v x z :=
  mul_nonneg (exp_pos _).le (sq_nonneg _)

theorem signal_nn (z : ℂ) : 0 ≤ signal b t v z :=
  sum_nonneg fun x _ => reading_nn b t v x z

theorem probe_sum (z : ℂ) : ∑ x, ‖probe b t v x z‖^2 =
    exp ((b.p:ℝ)*‖z‖^2) * signal b t v z := by
  rw [signal,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [reading,← mul_assoc,← exp_add,neg_mul,add_neg_cancel,exp_zero,one_mul]

variable [NeZero L] [NeZero H]

theorem reading_shift (x : Cell L H) (s : Site) (w : ℂ) :
    reading b t v x (w+Z s) = reading b t v (land x s) w := by
  rw [reading,reading,probe_shift,norm_smul,norm_pow,bridge_norm,mul_pow,
    ← exp_nat_mul,← exp_nat_mul,← mul_assoc,← Real.exp_add]
  congr 2
  push_cast
  ring

theorem reading_global (x : Cell L H) (w : ℂ) :
    reading b t v x w = reading b t v 0 (w+Z (loc x)) := by
  rw [reading_shift,land,cellOf_loc,zero_add]

theorem reading_contact (x : Cell L H) (w : ℂ) :
    reading .two t v x w = density t v (w+Z (loc x)) := by
  rw [reading_global,reading,probe,show localRow t (0 : Cell L H) = row t from
    funext (local_origin t)]
  change exp (-(↑(2:ℕ):ℝ)*_) * _ = _
  norm_num [density,Scan.read,Scan.jet,Jets.pair]

theorem reading_sample (x : Cell L H) : reading .two t v x 0 = sample (lower L H t) v x := by
  rw [reading_contact,zero_add,density,sample_norm]

theorem signal_shift (s : Site) (z : ℂ) : signal b t v (z+Z s) = signal b t v z := by
  simp_rw [signal,reading_shift]
  exact land_sum _ (fun x => reading b t v x z)

theorem signal_max :
    ∃ z ∈ tile 1 1 0, ∀ w, signal b t v w ≤ signal b t v z := by
  have hn : (tile 1 1 0).Nonempty :=
    ⟨0,mem_tile.mpr ⟨⟨le_rfl,le_add_of_nonneg_right (width_pos 1).le⟩,
      ⟨le_rfl,le_add_of_nonneg_right (height_pos 1).le⟩⟩⟩
  obtain ⟨z,hz,hm⟩ := (compact_tile ..).exists_isMaxOn hn (signal_cont b t v).continuousOn
  refine ⟨z,hz,fun w => ?_⟩
  obtain ⟨s,hs⟩ := cover_tile 1 1 0 w
  rw [zero_add] at hs
  have h := hm (shift_back hs)
  have he := signal_shift b t v (turn 1 1 s) (w-Z (turn 1 1 s))
  rw [sub_add_cancel] at he
  exact he.le.trans h

end FCI.Box
