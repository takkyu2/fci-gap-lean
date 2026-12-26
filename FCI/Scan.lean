module

public import FCI.CensusMargin
public import FCI.CostTransport

/-!
# The two successive contact measurements
-/

@[expose] public section
noncomputable section
namespace FCI
open Fock Jets Estimate

inductive Scan
  | two
  | three
  deriving DecidableEq

namespace Scan

def p : Scan → ℕ | two => 2 | three => 3
def r : Scan → ℕ | two => 1 | three => 2
def u : Scan → ℕ | two => 5 | three => 6
def w : Scan → ℕ | two => 4 | three => 6

theorem marks (b : Scan) : (b.p,b.r,b.u,b.w) = (2,1,5,4) ∨
    (b.p,b.r,b.u,b.w) = (3,2,6,6) := by cases b <;> decide

def which {ι : Type} [Fintype ι] [DecidableEq ι] (b : Scan) (i j : ι) :=
  tag i j b.r b.u b.w

theorem which_le {ι : Type} [Fintype ι] [DecidableEq ι] (b : Scan) (i j : ι)
    (s : Finset ι) : b.which i j s ≤ 6 := by
  unfold which tag
  cases b <;> split_ifs <;> decide

def jet {E : Type} [AddCommGroup E] [Module ℂ E]
    (b : Scan) (a : ℕ → E →ₗ[ℂ] E) (v : E) (n : ℕ) :=
  match b with
  | two => w₂ a v n 0 1
  | three => w₃ a v n 0 1 2

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def read (b : Scan) (f : ι → ℂ → ℂ) (v : State ι) (z : ℂ) :=
  b.jet (jets f z) v 0

theorem diff (b : Scan) {f : ι → ℂ → ℂ} (hf : ∀ i, Differentiable ℂ (f i)) (v : State ι) :
    Differentiable ℂ (b.read f v) := by
  cases b
  · exact pair_diff hf v
  · exact triple_diff hf v

theorem iter (b : Scan) {f : ι → ℂ → ℂ} (hf : ∀ i, Differentiable ℂ (f i))
    (v : State ι) (n : ℕ) (z : ℂ) :
    iteratedDeriv n (b.read f v) z = b.jet (jets f z) v n := by
  cases b
  · exact congrFun (iter_pair hf v n) z
  · exact congrFun (iter_triple hf v n) z

variable {X : Type} {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace ℂ (E x)] {d : X → ℝ} {v : ∀ x, E x}
  {a : ∀ x, ℕ → E x →ₗ[ℂ] E x} {c : ∀ x, E x →ₗ[ℂ] E x}

theorem transport (b : Scan) (h : Through a c v d) (n : ℕ) :
    (fun x => c x (b.jet (a x) (v x) n)) ∈ small d := by
  cases b
  · exact h.pair n 0 1
  · exact h.triple n 0 1 2

theorem costs (b : Scan) (h : Rows a)
    (hd : (fun x => a x 0 (a x 1 (v x))) ∈ small d)
    (ht : b = two → (fun x => w₃ (a x) (v x) 2 0 1 2) ∈ small d) :
    (∀ n < b.r, (fun x => b.jet (a x) (v x) n) ∈ small d) ∧
    (∀ n < b.u, (fun x => a x 0 (b.jet (a x) (v x) n)) ∈ small d) ∧
    (∀ n < b.w, (fun x => a x 1 (b.jet (a x) (v x) n)) ∈ small d) := by
  cases b with
  | two =>
    obtain ⟨h₁,h₄,h₅⟩ := h.pair_cost hd (ht rfl)
    exact ⟨h₁,h₅,h₄ 1 (by decide)⟩
  | three =>
    obtain ⟨h₂,h₆⟩ := h.triple_cost hd
    exact ⟨h₂,h₆ 0 (by decide),h₆ 1 (by decide)⟩

end Scan
end FCI
