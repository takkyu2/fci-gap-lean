module

public import FCI.Scan

/-!
# From sampled jets to physical orbitals with leakage

Only slopes bounded uniformly across the family are allowed in the
triangular change of frame.
-/

@[expose] public section
noncomputable section
namespace FCI.Estimate
open Fock Jets

variable {X : Type} {ι : X → Type} [∀ x, Fintype (ι x)] [∀ x, DecidableEq (ι x)]

structure Readout (a : ∀ x, ℕ → Op (ι x)) (i j : ∀ x, ι x)
    (U V : ∀ x, ι x → ℂ) where
  c₀ : X → ℂ
  c₁ : X → ℂ
  c₂ : X → ℂ
  B : ℝ
  b₀ : ∀ x, ‖c₀ x‖ ≤ B
  b₁ : ∀ x, ‖c₁ x‖ ≤ B
  b₂ : ∀ x, ‖c₂ x‖ ≤ B
  zero : ∀ x v, ann (i x) v = c₀ x • a x 0 v + mode (U x) v
  one : ∀ x v, ann (j x) v = c₁ x • a x 1 v + c₂ x • a x 0 v + mode (V x) v

variable {a : ∀ x, ℕ → Op (ι x)} {i j : ∀ x, ι x}
    {U V : ∀ x, ι x → ℂ} {v : ∀ x, State (ι x)} {d : X → ℝ}

theorem Readout.first (h : Readout a i j U V)
    (ha : (fun x => a x 0 (v x)) ∈ small d)
    (hu : (fun x => mode (U x) (v x)) ∈ small d) :
    (fun x => ann (i x) (v x)) ∈ small d := by
  simp_rw [h.zero]
  exact (small d).add_mem (small_smul h.b₀ ha) hu

theorem Readout.second (h : Readout a i j U V)
    (ha : (fun x => a x 0 (v x)) ∈ small d)
    (hb : (fun x => a x 1 (v x)) ∈ small d)
    (hu : (fun x => mode (V x) (v x)) ∈ small d) :
    (fun x => ann (j x) (v x)) ∈ small d := by
  simp_rw [h.one]
  exact (small d).add_mem ((small d).add_mem (small_smul h.b₁ hb) (small_smul h.b₂ ha)) hu

variable {f : ∀ x, ι x → ℂ → ℂ} {z : ℂ}

def atJet (f : ∀ x, ι x → ℂ → ℂ) (z : ℂ) (x : X) := jets (f x) z

theorem Rows.upper (h : Rows (atJet f z))
    (hu : (fun x => mode (U x) (v x)) ∈ small d) :
    Through (atJet f z) (fun x => mode (U x)) v d :=
  h.through hu (fun _ _ _ => mode_mode ..)

theorem Rows.double (h : Rows (atJet f z))
    (hu : (fun x => ann (j x) (ann (i x) (v x))) ∈ small d) :
    Through (atJet f z) (fun x => (ann (j x)).comp (ann (i x))) v d := by
  refine h.even hu (fun x k w => ?_)
  simp only [LinearMap.comp_apply,atJet,jets,ann_mode,map_neg,neg_neg]

structure Paid (b : Scan) (a : ∀ x, ℕ → Op (ι x)) (i j : ∀ x, ι x)
    (U V : ∀ x, ι x → ℂ) (v : ∀ x, State (ι x)) (d : X → ℝ) : Prop where
  contact : (fun x => a x 0 (a x 1 (v x))) ∈ small d
  extra : b = .two → (fun x => w₃ (a x) (v x) 2 0 1 2) ∈ small d
  first : (fun x => mode (U x) (v x)) ∈ small d
  second : (fun x => mode (V x) (v x)) ∈ small d
  both : (fun x => ann (j x) (ann (i x) (v x))) ∈ small d

theorem Paid.spectators {b : Scan} (h : Paid b (atJet f z) i j U V v d)
    (ha : Rows (atJet f z)) (hr : Readout (atJet f z) i j U V) :
    (∀ n < b.r, (fun x => b.jet (atJet f z x) (v x) n) ∈ small d) ∧
    (∀ n < b.u, (fun x => ann (i x) (b.jet (atJet f z x) (v x) n)) ∈ small d) ∧
    (∀ n < b.w, (fun x => ann (j x) (b.jet (atJet f z x) (v x) n)) ∈ small d) := by
  obtain ⟨h₀,h₁,h₂⟩ := b.costs ha h.contact h.extra
  have hw : b.w ≤ b.u := by cases b <;> decide
  exact ⟨h₀,fun n hn => hr.first (h₁ n hn) (b.transport (ha.upper h.first) n),
    fun n hn => hr.second (h₁ n (lt_of_lt_of_le hn hw)) (h₂ n hn)
      (b.transport (ha.upper h.second) n)⟩

end FCI.Estimate
