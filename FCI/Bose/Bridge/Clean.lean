module

public import FCI.Bose.Bridge.Reset

/-!
# Clean sites and the exact binary range of the reset channels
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

def Clean (S : Finset ι) (v : Room ι) : Prop :=
  ∀ i ∈ S, retain i v = v

theorem Clean.enlarge {v : Room ι} (hv : Clean S v) (hi : i ∉ S) (a : Outcome) :
    Clean (insert i S) (reset i a v) := by
  intro j hj
  rcases mem_insert.mp hj with rfl|hj
  · apply PiLp.ext
    intro s
    rw [retain_at]
    split
    · rfl
    next hs =>
      cases a with
      | none => rw [reset,retain_at,ite_eq_right hs]
      | some a =>
        rw [reset,drain]
        split
        · rfl
        rw [unit_val,ite_eq_right (show s j ≠ 0 from fun he => hs (by simp [he]))]
  obtain ⟨d,hd⟩ := reset_local (mem_singleton_self i) a
  have ht : Loss.Body S 0 (retain j) := mark_body _ hj _
  rw [ht.disjoint hd (disjoint_singleton_right.mpr hi),hv _ hj]

theorem Clean.range {v : Room ι} (h : Clean univ v) : ∃ ψ : State ι, put ι ψ = v := by
  let ψ : State ι := WithLp.toLp 2 (fun s => v (digits design.buffer s))
  refine ⟨ψ,PiLp.ext fun s => ?_⟩
  by_cases hs : binary s
  · rw [put,spin_val ψ hs]
    change v (digits design.buffer (occupied s)) = _
    rw [write_digits hs]
  rw [put,spin_zero _ hs]
  unfold binary at hs
  push Not at hs
  obtain ⟨i,hi⟩ := hs
  conv_rhs => rw [← h i (mem_univ i),retain_at,ite_eq_right hi.not_ge]

end FCI.Bose.Bridge
