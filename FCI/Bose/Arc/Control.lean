module

public import FCI.Bose.Arc.Profiles

/-!
# Uniform gap during a partially selected, phase-compensated displacement
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical.Arc
open Box MeasureTheory Hol
open _root_.FCI.Frame
open Matrix
variable {L H : ℕ} {t : Twist} {z w : ℂ}
open Fock (Orb Hopping)
variable {r C B s δ : ℝ} [NeZero L] [NeZero H]
variable {p q : Mask L H} {A : Mono L H} {u : ℂ} {η : Twist}

structure Assured (t : Twist) (X : Lift L H) : Prop where
  samples : Samples t X
  cover : Covered t X
  bound : ∀ ψ : Double L H, ∃ φ : Double L H,
    Grounded t X (inverse t X) φ ∧ 1/25 * ‖ψ-φ‖^2 ≤ chargeCost t X (inverse t X) ψ

theorem Assured.recover {X : Lift L H} (h : Assured t X) :
    Inverts t X (inverse t X) := h.cover.inverts h.samples

theorem Assured.pos {X : Lift L H} (h : Assured t X) :
    Coercive (metric t X) := h.cover.coercive h.samples

structure Control (R : ℝ) where
  δ : ℝ
  pos : 0 < δ
  side : ℕ
  bound : ∀ {L H : ℕ} [NeZero L] [NeZero H], side ≤ L → side ≤ H →
    ∀ (t η : Twist) (p q : Mask L H) (u : ℂ) (g : Gauge L H), ‖u‖ ≤ R →
      Bose.Sends L H t η u → Balanced δ p q → (∀ i, ‖g i‖ = 1) →
      Assured t (layers t p q u g)

omit [NeZero L] [NeZero H] in
theorem controls (R : ℝ) : Nonempty (Control R) := by
  obtain ⟨δ,hd,h⟩ := switching R
  obtain ⟨m,hm⟩ := measured_gap
  refine ⟨δ,hd,m,fun {L H} _ _ hl hh t η p q u g hu he hs hg => ?_⟩
  have hX := layers_samples t p q u g
  have hc := h t η p q u g hu he hs hg
  have hi := hc.inverts hX
  exact ⟨hX,hc,hm L H hl hh t _ _ hX hi (hc.band hi)⟩

theorem Control.line {R : ℝ} (C : Control R)
    (hl : C.side ≤ L) (hh : C.side ≤ H) (a : Site) (ha : ‖Bose.pos a‖ ≤ R)
    (t : Twist) (b : ℝ) (hb : b ∈ Set.Icc (0:ℝ) 1) (hp : Balanced C.δ p q)
    (g : Gauge L H) (hg : ∀ i, ‖g i‖ = 1) :
    Assured t (layers t p q (b*Bose.pos a) g) := by
  refine C.bound hl hh t _ p q _ g ?_ (torus_sends t a b) hp hg
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hb.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hb.2).trans ha

end FCI.Bose.Canonical.Arc
