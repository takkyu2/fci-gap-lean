module

public import FCI.Bose.Cap.Accumulation

/-!
# Keeping all distant pairs of onsite detectors and the diagonal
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
variable {σ : Type} [Fintype σ] {D : σ → Word ι → ℂ} {A : Ket ι K → Ket ι K}
    {T : ℝ} {d : σ → ι → Bool}

def remote {α : Type} (b : Bool) (v : α) [Norm α] : ℝ :=
  if b then ‖v‖^2 else 0

theorem remote_le {α : Type} [Norm α] (b : Bool) (v : α) : remote b v ≤ ‖v‖^2 := by
  unfold remote; split
  · exact le_rfl
  · exact sq_nonneg _

theorem remote_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (b : Bool) (v : E) (r : ℂ) :
    remote b (r • v) = ‖r‖^2 * remote b v := by
  unfold remote; split <;> simp [norm_smul,mul_pow]

def highPairs (a : ℝ) (g : ι → ι → Bool) (v : Ket ι K) :=
  ∑ i, ∑ j, remote (g i j) (mark K i (gate a) (mark K j (gate a) v))

omit [DecidableEq ι] in
theorem mark_square (a : ℝ) (i : ι) (v : Ket ι K) :
    mark K i (gate a) (mark K i (gate a) v) = mark K i (penalty a) v := by
  apply PiLp.ext
  intro s
  simp only [mark_at,penalty,Complex.ofReal_pow]
  ring

theorem high_reserved (a : ℝ) (v : Ket ι K) {g : ι → ι → Bool} (hg : ∀ i, g i i = false) :
    tolls a v + highPairs a g v ≤ ‖deterrent K a v‖^2 := by
  rw [deterrent_sq,tolls,highPairs,←sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have he : ‖mark K i (penalty a) v‖^2 = ∑ j, if j = i then ‖mark K j (penalty a) v‖^2 else 0 := by simp
  rw [he]
  rw [←sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  by_cases hij : j = i
  · subst j
    simp [remote, hg, mark_square]
  simp only [hij,ite_false,zero_add]
  exact remote_le ..

theorem Represents.save_high (hr : Represents D A) (h : Cut a c) (hv : Limited c v)
    (he : Light T c D d) {g : ι → ι → Bool} (hg : ∀ i, g i i = false) :
    ‖A v‖^2 + mixedPairs a D d v + tolls a v + highPairs a g v ≤
      ‖clip c (A v) + deterrent K a v‖^2 + totalError T*tax a*due a v := by
  linarith only [hr.saved h hv he,high_reserved a v hg]

end FCI.Bose.Cap
