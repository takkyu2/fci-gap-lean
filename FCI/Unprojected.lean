module

public import FCI.FixedPath

/-!
# The uniform gap in the unprojected two-orbital model
-/

@[expose] public section
noncomputable section
open Real Finset
open Module
namespace FCI.Level
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- Eigenvalues in increasing order with multiplicities. The three
witnessed indices are the first, the third and the fourth. -/
def FirstFour (A : Module.End ℂ E) (c η Δ : ℝ) : Prop :=
  ∃ (h : A.IsSymmetric) (n : ℕ) (hn : finrank ℂ E = n) (i j k : Fin n),
    i.val = 0 ∧ j.val = 2 ∧ k.val = 3 ∧
    let e := fun p : Fin n => h.eigenvalues hn p.rev
    c-η ≤ e i ∧ e j ≤ c+η ∧ c+Δ ≤ e k ∧ e j - e i ≤ ((2:ℕ):ℝ)*η ∧ Δ-η ≤ e k - e j

theorem Levels.firstFour {A : Module.End ℂ E} {c η Δ : ℝ} (h : Levels A c η Δ) :
    FirstFour A c η Δ := by
  obtain ⟨ha,hd,hh⟩ := h
  exact ⟨ha,_,rfl,⟨0,by omega⟩,⟨2,by omega⟩,⟨3,hd⟩,rfl,rfl,rfl,hh⟩

end FCI.Level

namespace FCI.Box

open _root_.FCI.Frame Fock Level
open scoped Fin.CommRing

/-- A single cutoff works throughout the tail of the thermodynamic sequence.
Both ensembles have the same gap bound, including after truncation at s = 1. -/
theorem fixed_gap :
    ∃ μ₀ d : ℝ, 0 < μ₀ ∧ 0 < d ∧ ∀ μ ∈ Set.Ioc 0 μ₀, ∀ K ≥ (1:ℝ),
    ∃ b > 0, ∃ m₀ R₀ : ℕ, ∀ r ≥ (0:ℝ), ∃ ε > 0,
    ∀ (L H N : ℕ) [NeZero L] [NeZero H], m₀ ≤ min L H →
    (max L H:ℕ) ≤ K*(min L H:ℕ) → L*H = 3*N →
    let η := exp (-b*√(min L H:ℕ))
    η ≤ μ*d/128 ∧ ∀ t : Twist, ∀ R ≥ R₀, ∀ W, LocalChange r ε W →
      ∀ s ∈ Set.Icc (0:ℝ) 1, let A := cutPath L H R t μ N W s
      Conserves A ∧ ∃ c : ℝ, FirstFour A c η (μ*d) ∧
        FirstFour (E := ↥(chargeSpace L H N)) (compress (chargeSpace L H N) A) c η (μ*d) := by
  obtain ⟨μ₀,d,hμ,hd,h⟩ := fixed_interval
  refine ⟨μ₀,d,hμ,hd,fun μ hu K hk => ?_⟩
  obtain ⟨b,hb,m₀,R₀,hr⟩ := h μ hu K hk
  refine ⟨b,hb,m₀,R₀,fun r hr' => ?_⟩
  obtain ⟨ε,he,hε⟩ := hr r hr'
  refine ⟨ε,he,?_⟩
  intro L H N _ _ hm hK hN
  obtain ⟨hw,hp⟩ := hε L H N hm hK hN
  refine ⟨hw,fun t R hR W hW s hs => ?_⟩
  have hx := hp t R hR W hW s hs
  obtain ⟨c,hl,hf⟩ := hx.2
  exact ⟨hx.1.charge,c,hl.firstFour,hf.firstFour⟩

end FCI.Box
