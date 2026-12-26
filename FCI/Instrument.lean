module

public import FCI.CellIntegral
public import FCI.SmoothLoss

/-!
# A common local representation of the full auxiliary energy

Every measurement is on the two physical orbitals. The upper band
contributes two one-row terms and the differentiated contact one
two-row term at every cell.
-/

@[expose] public section
noncomputable section
open Real Finset MeasureTheory Metric
namespace FCI.Box
open Fock _root_.FCI.Frame

abbrev Kind := Option (Fin 2)

def intensity (i : Kind) (z : ℂ) : ℝ :=
  match i with
  | none => 2/π * exp (-2*‖z‖^2)
  | some _ => 1/π

theorem intensity_nn (i : Kind) (z : ℂ) : 0 ≤ intensity i z := by
  cases i <;> simp only [intensity] <;> positivity

theorem intensity_le (i : Kind) (z : ℂ) : intensity i z ≤ 2/π := by
  cases i with
  | some _ => exact div_le_div_of_nonneg_right (by norm_num) pi_pos.le
  | none =>
    rw [intensity]
    exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖z‖]))

theorem intensity_cont (i : Kind) : Continuous (intensity i) := by
  cases i
  · change Continuous (fun z : ℂ => (2/π) * exp (-2*‖z‖^2))
    fun_prop
  · exact continuous_const

variable {L H : ℕ}

def eventRows (t : Twist) (x : Cell L H) (i : Kind) (z : ℂ) : Word L H :=
  match i with
  | none => button .two t z x
  | some j => leakWord t j x

def hit (t : Twist) (x : Cell L H) (i : Kind) (z : ℂ) (v : Space L H) :=
  word (eventRows t x i z) v

theorem hit_cont (t : Twist) (x : Cell L H) (i : Kind) (v : Space L H) :
    Continuous (fun z => hit t x i z v) := by
  cases i with
  | none => exact (probe_diff t x .two v).continuous
  | some _ => exact continuous_const

def cellCost (t : Twist) (x : Cell L H) (v : Space L H) : ℝ :=
  ∑ i : Kind, ∫ z in tile 1 1 0, intensity i z * ‖hit t x i z v‖^2

def far [NeZero L] [NeZero H] (t : Twist) (u : Cell L H) (R : ℝ) (v : Space L H) : ℝ :=
  ∑ x, if sep u x ≤ R then 0 else cellCost t x v

theorem event_int (t : Twist) (x : Cell L H) (i : Kind) (v : Space L H) :
    IntegrableOn (fun z => intensity i z * ‖hit t x i z v‖^2) (tile 1 1 0) :=
  ((intensity_cont i).mul ((hit_cont t x i v).norm.pow 2)).continuousOn.integrableOn_compact
    (compact_tile ..)

theorem cell_nn (t : Twist) (x : Cell L H) (v : Space L H) : 0 ≤ cellCost t x v :=
  sum_nonneg fun _ _ => integral_nonneg fun _ => mul_nonneg (intensity_nn ..) (sq_nonneg _)

variable [NeZero L] [NeZero H]

theorem cell_aux (t : Twist) (v : Space L H) : ∑ x, cellCost t x v = aux t v := by
  have hn (x : Cell L H) : (∫ z in tile 1 1 0, intensity none z * ‖hit t x none z v‖^2) =
      2/π * ∫ z in tile 1 1 0, reading .two t v x z := by
    simp only [intensity,hit,eventRows,button_read,reading,Scan.p,Nat.cast_ofNat,
      mul_assoc,integral_const_mul]
  have hs (x : Cell L H) (i : Fin 2) :
      (∫ z in tile 1 1 0, intensity (some i) z * ‖hit t x (some i) z v‖^2) = leakage t v x i := by
    change (∫ _ in tile 1 1 0, 1/π * leakage t v x i) = _
    rw [setIntegral_const,area,smul_eq_mul,Nat.cast_one]
    field_simp
  simp only [cellCost,Fintype.sum_option,hn,hs,sum_add_distrib,← mul_sum]
  rw [aux,contact_cells,excessCost,(lower_proj t).compl.count,add_comm]
  congr 1
  exact (Fintype.sum_prod_type (fun i => ‖mode ((1-lower L H t) i) v‖^2)).symm

theorem far_nn (t : Twist) (u : Cell L H) (R : ℝ) (v : Space L H) : 0 ≤ far t u R v :=
  sum_nonneg fun _ _ => by split; exact le_rfl; exact cell_nn ..

structure Instrument (P : Envelope) : Prop where
  localize : ∀ {L H : ℕ} [NeZero L] [NeZero H] (t : Twist) (x : Cell L H)
    (i : Kind) (z : ℂ), z ∈ tile 1 1 0 → Active P x x (eventRows t x i z)

theorem instrument : ∃ P, Instrument P := by
  obtain ⟨r,h⟩ := some_rate
  obtain ⟨B,hB,hb⟩ := h.projections
  obtain ⟨C,hC,hc⟩ := h.shape_bound (1+span 1 1)
  let P : Envelope := ⟨r/4,1+B+C,by linarith [h.pos],by linarith⟩
  have he : 2*P.r = r/2 := by change 2*(r/4) = _; ring
  refine ⟨P,⟨fun {L H} _ _ t x i z hz => ?_⟩⟩
  have hl : ‖z‖ ≤ span 1 1 := by simpa only [dist_zero_right] using tile_dist hz
  have hj (n : ℕ) (hn : n ≤ 1) : Rooted (2*P.r) P.C x (jetRow t x z n) := by
    rw [he]
    apply Rooted.mono (C := C) _ (by change C ≤ 1+B+C; linarith)
    intro p
    have hw (w) (hw : w ∈ sphere z 1) :
        ‖localRow t x p w‖ ≤ decay (r/2) x p.1 * C := by
      rw [local_entry]
      have h' := mem_sphere.mp hw
      rw [dist_eq_norm] at h'
      exact entry_decay h.pos.le (hc _ _ (by linarith [norm_le_norm_sub_add w z])) t x p.1
    apply (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n
      (by norm_num : (0:ℝ) < 1) (local_diff t x p).diffContOnCl hw).trans
    interval_cases n <;> simp [mul_comm]
  cases i with
  | some i =>
    refine ⟨le_of_eq_of_le (show (eventRows t x (some i) z).length = 1 by rfl) (by decide),
      fun f hf => Or.inl ?_⟩
    rw [List.mem_singleton.mp hf,he]
    exact (hb t x i).2.mono (by change B ≤ 1+B+C; linarith)
  | none =>
    refine ⟨by rw [eventRows,button_length]; decide,fun f hf => Or.inl ?_⟩
    simp only [eventRows,button,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl <;> exact hj _ (by decide)

end FCI.Box
