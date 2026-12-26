module

public import FCI.Bose.Spin.Fit

/-!
# Local indistinguishability far from both seams on sufficiently large boxes
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Box Fock Cooling Screen
open Box.Mesh (Clear readout CrossTest)
variable {L H N n : ℕ} [NeZero L] [NeZero H] {t s : Twist} {x : Cell L H}
    {A B : EndC L H} {r C μ m R ε δ : ℝ}
    {i j : Orb (Cell L H)} {u v w : Space L H}

open Box.Mesh (grid)

def Interior (D U a m : ℝ) :=
  ∀ (L H N : ℕ) [NeZero L] [NeZero H], L*H = 2*N →
    30*(D*m) ≤ L → 30*(D*m) ≤ H → (L:ℝ) ≤ U*m → (H:ℝ) ≤ U*m →
    ∀ (t : Twist) (x : Cell L H) (A : EndC L H),
      Test x m A → Clear x (D*m+m+m) →
      ∀ v ∈ ground L H t N, |Net.offsetMean (ground L H t N) v A| ≤ exp (-a*m)*‖v‖^2

theorem interior (U : ℝ) :
    ∃ D ≥ 1, ∃ a > 0, ∀ᶠ m : ℝ in atTop, Interior D (U*D) a m := by
  obtain ⟨μ,δ,_,hd,b,h⟩ := isolated
  obtain ⟨p⟩ := bounds
  obtain ⟨C,hc,he⟩ := Net.control
  obtain ⟨a,ha,hf⟩ := p.fit (U*p.reach μ δ) hc hd
  have hr := p.reach_ge μ hd
  refine ⟨_,hr,a,ha,?_⟩
  filter_upwards [hf,eventually_ge_atTop (1:ℝ),eventually_ge_atTop (b:ℝ)] with m hf hm h₀
  intro L H N _ _ hh hl hh' hl₁ hh₁ t x A ht hx v hv
  have hq : (b:ℝ) ≤ 30*(p.reach μ δ*m) := by
    linarith only [h₀,hm,le_mul_of_one_le_left (zero_le_one.trans hm) hr]
  have hg := h L H N (Nat.cast_le.mp (hq.trans hl)) (Nat.cast_le.mp (hq.trans hh')) hh
  obtain ⟨hb,hu⟩ := hf.2 L H N hh hl₁ hh₁
  let _ : NeZero (grid a m) := ⟨by have := hf.1; omega⟩
  exact (p.patch hh hg ht hl hh' hx hc he hf.1 hb hv).trans
    (mul_le_mul_of_nonneg_right hu (sq_nonneg _))

end FCI.Bose.Spin
