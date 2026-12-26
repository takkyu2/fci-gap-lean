module

public import FCI.Cooling

/-!
# The physical kernel resolved by particle number
-/

@[expose] public section
noncomputable section
open Finset
open scoped InnerProductSpace
namespace FCI.Fock

variable {ι : Type} [Fintype ι] [DecidableEq ι] {v : State ι} {n : ℕ} {A : Op ι}

theorem Sector.mode_zero (h : Sector 0 v) (f : ι → ℂ) : Fock.mode f v = 0 := by
  have he (i : ι) : ann i v = 0 := by
    apply PiLp.ext
    intro s
    have hv : v (insert i s) = 0 := by
      by_contra hn
      exact (card_pos.mpr (insert_nonempty i s)).ne' (h _ hn)
    simp [ann_at,hv]
  simp [mode_apply,he]

theorem Sector.mask_eq (h : Sector n v) : mask (· = n) v = v := by
  apply PiLp.ext
  intro s
  by_cases hs : v s = 0
  · simp [mask_at,hs]
  simp [mask_at,h _ hs]

theorem slices_sum (v : State ι) :
    ∑ n ∈ range (Fintype.card ι + 1), slice n v = v := by
  apply PiLp.ext
  intro s
  rw [← observe_at,map_sum,sum_eq_single s.card]
  · simp [slice_at]
  · intro n _ hn
    simp [slice_at,Ne.symm hn]
  · exact fun h => False.elim (h (mem_range.mpr (Nat.lt_succ_of_le (card_le_univ s))))

theorem Conserves.at_slice (h : Conserves A) (v : State ι) (n : ℕ) :
    Sector n (A (slice n v)) :=
  mem_sector.mp (h.sector _ _ (mem_sector.mpr (slice_sector n v)))

theorem Conserves.energy_sum (h : Conserves A) (v : State ι) :
    energy A v = ∑ n ∈ range (Fintype.card ι + 1), energy A (slice n v) := by
  unfold energy
  conv_lhs => arg 1; rhs; rhs; rw [← slices_sum v]
  rw [map_sum,inner_sum,Complex.re_sum]
  refine sum_congr rfl fun n _ => ?_
  change _ = (⟪mask (· = n) v,A (slice n v)⟫_ℂ).re
  rw [mask_symm,(h.at_slice v n).mask_eq]

end FCI.Fock

namespace FCI.Box
open Fock
variable {L H n N : ℕ} [NeZero L] [NeZero H] {t : Twist} {v : Space L H}

theorem ground_slice (hz : aux t v = 0) (n : ℕ) : slice n v ∈ ground L H t n := by
  obtain ⟨hl,hp⟩ := aux_zero hz
  refine ⟨slice_sector n v,?_,?_⟩
  · cases n with
    | zero => exact fun i => (slice_sector 0 v).mode_zero _
    | succ m => exact hl.slice m
  intro z
  simp only [Jets.pair,Jets.w₂,Jets.jets] at hp ⊢
  match n with
  | 0 => rw [(slice_sector 0 v).mode_zero,map_zero]
  | 1 => exact ((slice_sector 1 v).mode _).mode_zero _
  | m+2 => rw [mode_slice,mode_slice,hp z,slice_zero]

theorem ground_index (hm : L*H = 3*N) (hv : v ∈ ground L H t n) (hne : v ≠ 0) :
    n ≤ N := by
  by_contra! h
  have hm' : 0 < L*H := Nat.mul_pos (NeZero.pos _) (NeZero.pos _)
  have ht := max_filling (show ZeroMode t n v from hv) (by omega) hne
  omega

omit [NeZero L] [NeZero H] in
theorem signed_sector (N : ℕ) (hv : Sector n v) :
    signed N v = (N - (n:ℝ)) * ‖v‖^2 := by
  rw [signed,signed_eq,count_energy,energy,hv.charge_eq,inner_smul_right,nat_re,sub_mul]

omit [NeZero L] [NeZero H] in
theorem debt_conserves (L H N : ℕ) : Conserves (debt L H N) := by
  intro w
  simp [debt]

end FCI.Box
