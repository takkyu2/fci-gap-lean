module

public import FCI.Bose.Cap.Outside

/-!
# Projection onto a fixed onsite capacity and the sum bound for its complement
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Cap
open Canonical Hol
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K n : ℕ}
    {i j : ι} {v w : Ket ι K} {f : ι → ℂ}
variable {p q : Word ι} {s : Config ι K} {c : ℕ} {a : ℝ}
variable {X Y : Word ι → ℂ} {far : Bool}

open scoped Classical

def clip (c : ℕ) (v : Ket ι K) : Ket ι K :=
  WithLp.toLp 2 fun s => if Within c s then v s else 0

def exceed (c : ℕ) (i : ι) (v : Ket ι K) : Ket ι K :=
  WithLp.toLp 2 fun s => if c < (s i).val then v s else 0

omit [DecidableEq ι] in
theorem clip_at (c : ℕ) (v : Ket ι K) (s : Config ι K) :
    clip c v s = if Within c s then v s else 0 := rfl

omit [DecidableEq ι] in
theorem exceed_at (c : ℕ) (i : ι) (v : Ket ι K) (s : Config ι K) :
    exceed c i v s = if c < (s i).val then v s else 0 := rfl

omit [DecidableEq ι] in
theorem limited_clip (c : ℕ) (v : Ket ι K) : Limited c (clip c v) := by
  intro s hs
  by_contra he
  rw [clip_at,ite_eq_right he] at hs
  contradiction

omit [DecidableEq ι] in
theorem outside_exceed (c : ℕ) (i : ι) (v : Ket ι K) : Outside c i (exceed c i v) := by
  intro s hs
  by_contra he
  rw [exceed_at,ite_eq_right he] at hs
  contradiction

theorem Limited.inner_clip (hv : Limited c v) (w : Ket ι K) :
    ⟪v,clip c w⟫_ℂ = ⟪v,w⟫_ℂ := by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  refine sum_congr rfl fun s _ => ?_
  by_cases he : v s = 0
  · rw [he,inner_zero_left,inner_zero_left]
  rw [clip_at,ite_eq_left (hv _ he)]

theorem exceed_ip (c : ℕ) (i : ι) (v : Ket ι K) :
    ip (exceed c i v) v = ‖exceed c i v‖^2 := by
  rw [← ip_self,ip,ip,PiLp.inner_apply,PiLp.inner_apply]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  rw [exceed_at]
  split <;> simp

theorem sum_exceed (c : ℕ) (v : Ket ι K) :
    ‖v‖^2 ≤ ‖clip c v‖^2 + ∑ i, ‖exceed c i v‖^2 := by
  simp only [PiLp.norm_sq_eq_of_L2]
  rw [sum_comm (f:=fun i s => ‖exceed c i v s‖^2),←sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  by_cases hs : Within c s
  · rw [clip_at,ite_eq_left hs]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)
  unfold Within at hs
  push Not at hs
  obtain ⟨i,hi⟩ := hs
  refine le_add_of_nonneg_of_le (sq_nonneg _) (le_trans ?_
    (single_le_sum (f:=fun i => ‖exceed c i v s‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)))
  rw [exceed_at,ite_eq_left hi]

end FCI.Bose.Cap
