module

public import FCI.Bose.Loss.Law

/-!
# Local erasure with explicit charge and support bounds
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Loss
open Canonical Cap Hol
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : ℕ}
    {i j : ι} {v w : Ket ι K} {s u : Config ι K} {S T : Finset ι}
    {d e : ℤ} {A B : Act ι K} {a b : ℝ}

theorem valve_empty (i : ι) (l : Digit K) (v : Ket ι K) (b : ℝ) :
    mark K i (gate b) (valve i 0 l v) = 0 := by
  apply PiLp.ext
  intro s
  rw [mark_at,valve,shift_at]
  by_cases he : (s i).val ≤ 1
  · rw [gate_binary b he,Complex.ofReal_zero,zero_mul]; rfl
  by_cases ha : amp 0 l (s i) = 0
  · rw [ha,zero_mul,mul_zero]; rfl
  have hm := legal ha
  have hh : l.val < (s i + l).val := by rw [Fin.val_add_eq_ite]; split <;> omega
  simp [amp,prob_reset _ _ hh] at ha

def scale (S : Finset ι) (f : ι → ℝ) (i : ι) : ℂ := if i ∈ S then f i else 1

theorem one_down (ha : a ∈ Set.Icc (0:ℝ) 1) (i j : ι) (l : Digit K) (v : Ket ι K) :
    down K j (valve i a l v) = (if j = i then (a:ℂ) else 1) • valve i a l (down K j v) := by
  by_cases h : j = i
  · subst j; rw [ite_eq_left rfl,attenuate _ ha]
  rw [ite_eq_right h,one_smul,attenuate_off h]

structure Bank (K : ℕ) (S : Finset ι) (f : ι → ℝ) where
  I : Type
  finite : Fintype I
  op : I → Act ι K
  degree : I → ℕ
  grade : ∀ u, degree u ≤ K*S.card
  body : ∀ u, Body S (degree u) (op u)
  card : Fintype.card I ≤ (K+1)^S.card
  law : ∀ v, ∑ u, ‖op u v‖^2 = ‖v‖^2
  pass : ∀ u i v, down K i (op u v) = scale S f i • op u (down K i v)
  cost : ∀ i b v, ∑ u, ‖mark K i (gate b) (op u v)‖^2 ≤ ‖mark K i (gate b) v‖^2
  reset : ∀ u i, i ∈ S → f i = 0 → ∀ b v, mark K i (gate b) (op u v) = 0

attribute [instance] Bank.finite

end FCI.Bose.Loss
