module

public import FCI.Bose.Bridge.Read

/-!
# Removing excess occupations while acting identically on hard-core states
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Bridge
open Fock Cooling Canonical Loss
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : ℕ}
    {S T : Finset ι} {d e : ℤ} {A B : Op ι} {i j : ι}
open Relax Cap
variable {X Y : Bounded ι}

abbrev Level := Digit Relax.capacity
abbrev Outcome := Option Level

def retain (i : ι) : MapAt ι := mark _ i (fun n => if n ≤ 1 then 1 else 0)
def drain (i : ι) (a : Level) : MapAt ι := if a.val ≤ 1 then 0 else unitAt i 0 a
def reset (i : ι) : Outcome → MapAt ι
  | none => retain i
  | some a => drain i a

omit [DecidableEq ι] in
theorem retain_at (i : ι) (v : Room ι) (s : Config ι Relax.capacity) :
    retain i v s = if (s i).val ≤ 1 then v s else 0 := by
  by_cases h : (s i).val ≤ 1 <;> simp [retain,mark_at,h]

theorem retain_adj (i : ι) : LinearMap.adjoint (retain i) = retain i :=
  (mark_symm i _).adjoint_eq

theorem reset_local (hi : i ∈ S) (a : Outcome) : ∃ d, Loss.Body S d (reset i a) := by
  cases a with
  | none => rw [reset,retain]; exact ⟨_,mark_body _ hi _⟩
  | some a =>
    rw [reset,drain]
    split
    · exact ⟨0,.zero _⟩
    exact ⟨_,unit_body hi ..⟩

theorem reset_put (i : ι) (a : Outcome) (ψ : State ι) :
    reset i a (put ι ψ) = if a = none then put ι ψ else 0 := by
  cases a with
  | none =>
    apply PiLp.ext
    intro s
    rw [reset,retain_at,ite_eq_left rfl]
    split
    · rfl
    next h => exact (spin_zero ψ (fun hs => h (hs i))).symm
  | some a =>
    rw [ite_eq_right (by simp : (some a : Outcome) ≠ none),reset,drain]
    split
    · rfl
    next ha =>
      apply PiLp.ext
      intro s
      rw [unit_val]
      split
      next hi =>
        apply spin_zero
        intro hh
        apply ha
        simpa only [step_eq,hi,zero_add,sub_zero] using hh i
      rfl

theorem drain_load (i : ι) (a : Level) :
    (LinearMap.adjoint (drain i a)).comp (drain i a) =
      if a.val ≤ 1 then 0 else unitAt i a a := by
  rw [drain]
  split
  · simp
  rw [unit_adj,unit_product]

theorem reset_complete (i : ι) :
    ∑ a, (LinearMap.adjoint (reset i a)).comp (reset i a) = LinearMap.id := by
  rw [Fintype.sum_option,reset,retain_adj]
  simp only [reset,drain_load]
  apply LinearMap.ext
  intro v
  apply PiLp.ext
  intro s
  rw [LinearMap.add_apply,LinearMap.comp_apply,PiLp.add_apply,retain_at,retain_at,
    LinearMap.sum_apply]
  change _ + EuclideanSpace.proj s _ = v s
  rw [map_sum,sum_eq_single (s i)]
  · split <;> simp_all [unit_diag]
  · intro a _ ha
    split
    · rfl
    change unitAt i a a v s = _
    rw [unit_diag,ite_eq_right (Ne.symm ha)]
  simp

end FCI.Bose.Bridge
