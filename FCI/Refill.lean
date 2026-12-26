module

public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Abel
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Simultaneous selective replacement, in finite volume

The state functional is **not** assumed tracial. In particular, the filters on
opposite sides of a local observable cannot be moved next to one another.
No commutation between different boxes is required. The expectation of the
overlap error is taken before summing. The small factor is the energy density.
-/

@[expose] public section

namespace FCI.Refill

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- Keep the state in the first outcome and replace a region in the second. -/
def patch (s f : A) (replace : A →ₗ[ℝ] A) : A →ₗ[ℝ] A where
  toFun O := s * O * s + f * replace O * f
  map_add' O O' := by simp only [map_add, mul_add, add_mul]; abel
  map_smul' c O := by simp [smul_add]

theorem patch_unital {s f : A} {r : A →ₗ[ℝ] A}
    (h : s*s + f*f = 1) (hr : r 1 = 1) : patch s f r 1 = 1 := by
  change s*1*s + f*r 1*f = _
  simpa [hr] using h

/-- Each sweep preserves the right annihilator of the ground space. -/
theorem patch_kills {s f P O : A} (r : A →ₗ[ℝ] A)
    (hs : s * P = P) (hf : f * P = 0) (ho : O * P = 0) :
    patch s f r O * P = 0 := by
  change (s*O*s + f*r O*f)*P = _
  simp only [add_mul, mul_assoc, hs, ho, hf, mul_zero, add_zero]

/-- The IMS error of a single filter. -/
def error (H u : A) : A := u * (H * u - u * H) + (u * H - H * u) * u

omit [Algebra ℝ A] in
theorem ims (s f H : A) (hs : s*s + f*f = 1) :
    (s*H*s + f*H*f - H) + (s*H*s + f*H*f - H) =
      error H (s-1) + error H f := by
  calc
    _ = s*H*s + f*H*f - (s*s + f*f)*H +
          (s*H*s + f*H*f - H*(s*s + f*f)) := by rw [hs, one_mul, mul_one]
    _ = _ := by unfold error; noncomm_ring

/-- Exact operator identity (R7). The charge shift commutes with the filters. -/
theorem local_cost {s f H C K J : A} {r : A →ₗ[ℝ] A} {a : ℝ}
    (hs : s*s + f*f = 1) (hsc : s*C = C*s) (hfc : f*C = C*f)
    (hr : r (H+C) = (H+C) - a • K + J) :
    patch s f r (H+C) - (H+C) =
      (s*H*s + f*H*f - H) + f*J*f - a • (f*K*f) := by
  change s*(H+C)*s + f*r (H+C)*f - (H+C) = _
  have hc : s*C*s + f*C*f = C := by
    rw [hsc, hfc, mul_assoc, mul_assoc, ← mul_add, hs, mul_one]
  rw [hr]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
  conv_lhs => arg 2; arg 2; rw [← hc]
  abel

/-- A one-region estimate in the original state, without division by energy. -/
theorem one_box (ω : A →ₗ[ℝ] ℝ) {s f H C K J : A} {r : A →ₗ[ℝ] A}
    {a boundary disturb : ℝ}
    (hs : s*s + f*f = 1) (hsc : s*C = C*s) (hfc : f*C = C*f)
    (hr : r (H+C) = (H+C) - a • K + J)
    (hb : ω (f*J*f) ≤ boundary)
    (hd : ω (error H (s-1)) + ω (error H f) ≤ 2*disturb) :
    ω (patch s f r (H+C) - (H+C)) ≤ boundary + disturb - a * ω (f*K*f) := by
  have he := congrArg ω (ims s f H hs)
  simp only [map_add] at he
  rw [local_cost hs hsc hfc hr, map_sub, map_add, map_smul, smul_eq_mul]
  linarith

/-- Order in Heisenberg picture. -/
def sweep (T : ℕ → A →ₗ[ℝ] A) : ℕ → A →ₗ[ℝ] A
  | 0 => LinearMap.id
  | n+1 => (sweep T n).comp (T n)

theorem sweep_kills (P : A) {T : ℕ → A →ₗ[ℝ] A}
    (hT : ∀ i O, O * P = 0 → T i O * P = 0)
    (n : ℕ) (O : A) (ho : O*P = 0) : sweep T n O * P = 0 := by
  induction n generalizing O with
  | zero => exact ho
  | succ n ih => exact ih _ (hT n _ ho)

/-- Error in applying the preceding regions to a single energy increment. -/
def overlap (T : ℕ → A →ₗ[ℝ] A) (D : A) (i : ℕ) :=
  sweep T i (T i D - D) - (T i D - D)

theorem overlap_kills {T : ℕ → A →ₗ[ℝ] A} {D P : A}
    (hT : ∀ i O, O * P = 0 → T i O * P = 0)
    (hd : D * P = 0) (i : ℕ) : overlap T D i * P = 0 := by
  have hx : (T i D - D)*P = 0 := by rw [sub_mul, hT i _ hd, hd, sub_zero]
  rw [overlap, sub_mul, sweep_kills P hT _ _ hx, hx, sub_zero]

theorem telescope (ω : A →ₗ[ℝ] ℝ) (T : ℕ → A →ₗ[ℝ] A) (D : A) (m : ℕ) :
    ω (sweep T m D) = ω D +
      ∑ i ∈ Finset.range m, (ω (T i D - D) + ω (overlap T D i)) := by
  induction m with
  | zero => simp [sweep]
  | succ m ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih]
    simp only [sweep, LinearMap.comp_apply, overlap, map_sub]
    ring

/-- Positive maps give a positive terminal energy for any order. -/
theorem positive_final [PartialOrder A] {ω : A →ₗ[ℝ] ℝ} {D : A}
    {T : ℕ → A →ₗ[ℝ] A} (hω : ∀ O, 0 ≤ O → 0 ≤ ω O)
    (hT : ∀ i O, 0 ≤ O → 0 ≤ T i O) (hd : 0 ≤ D) (n : ℕ) :
    0 ≤ ω (sweep T n D) := by
  apply hω
  induction n generalizing D with
  | zero => exact hd
  | succ n ih => exact ih (hT n _ hd)

/-- R6 before taking any limits. The hypotheses on both errors carry a
factor of the *actual* energy density e, which may be zero. -/
theorem finite_refill (ω : A →ₗ[ℝ] ℝ) (T : ℕ → A →ₗ[ℝ] A) (D : A)
    (m : ℕ) {e a volume allowance score bd cross : ℝ}
    (hinit : ω D ≤ e * volume * (1 + allowance))
    (hfinal : 0 ≤ ω (sweep T m D))
    (hlocal : ∀ i < m, ω (T i D - D) ≤ e * bd - a * score)
    (hcross : ∀ i < m, ω (overlap T D i) ≤ e * cross) :
    m * a * score ≤ e * (volume * (1+allowance) + m * (bd+cross)) := by
  rw [telescope] at hfinal
  have ht := Finset.sum_le_sum (s := Finset.range m)
    (fun i hi => add_le_add (hlocal i (Finset.mem_range.mp hi))
      (hcross i (Finset.mem_range.mp hi)))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at ht
  linarith

end FCI.Refill
