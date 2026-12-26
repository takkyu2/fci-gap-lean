module

public import FCI.Bose.Cap.Intertwine

/-!
# Uniqueness from real tests on the smaller space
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
variable {u : Ket ι c} {d : ℕ}

omit [DecidableEq ι] in
theorem Limited.add (hv : Limited c v) (hw : Limited c w) : Limited c (v+w) := by
  intro s hs
  by_cases he : v s = 0
  · rw [PiLp.add_apply,he,zero_add] at hs
    exact hw s hs
  exact hv s he

omit [DecidableEq ι] in
theorem Limited.sub (hv : Limited c v) (hw : Limited c w) : Limited c (v-w) := by
  intro s hs
  by_cases he : w s = 0
  · rw [PiLp.sub_apply,he,sub_zero] at hs
    exact hv s hs
  exact hw s he

omit [DecidableEq ι] in
theorem Limited.exists_pad (hv : Limited c v) (h : c ≤ K) :
    ∃ u : Ket ι c, pad h u = v := by
  refine ⟨WithLp.toLp 2 (fun s => v (widen h s)),(pad_limited h _).ext hv h ?_⟩
  intro s
  rw [pad_at]

theorem Limited.eq (hv : Limited c v) (hw : Limited c w) (h : c ≤ K)
    (he : ∀ u : Ket ι c, ip (pad h u) v = ip (pad h u) w) : v = w := by
  obtain ⟨u,hu⟩ := (hv.sub hw).exists_pad h
  have hh : ip (v-w) (v-w) = 0 := by
    rw [ip,inner_sub_right,Complex.sub_re,←ip,←ip,←hu,he,sub_self]
  rw [ip_self,sq_eq_zero_iff,norm_eq_zero,sub_eq_zero] at hh
  exact hh

omit [DecidableEq ι] in
theorem pad_deterrent (h : c ≤ K) (a : ℝ) (u : Ket ι c) :
    deterrent K a (pad h u) = pad h (deterrent c a u) := by
  simp only [deterrent,LinearMap.sum_apply,pad_mark,map_sum]

omit [DecidableEq ι] in
theorem limited_shield (h : c ≤ K) (a : ℝ) (A : Ket ι K → Ket ι K) (u : Ket ι c) :
    Limited c (shield c a A (pad h u)) := by
  rw [shield,pad_deterrent]
  exact (limited_clip c _).add (pad_limited h _)

theorem penalty_mark (a : ℝ) (i : ι) (v w : Ket ι K) :
    ip w (mark K i (penalty a) v) = ip (mark K i (gate a) w) (mark K i (gate a) v) := by
  rw [ip,ip,mark_symm,mark_square]

end FCI.Bose.Cap
