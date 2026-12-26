module

public import FCI.Bose.Canonical.SpinCharge
public import FCI.Bose.RowBudget

/-!
# Uniform exponential locality and the unconditional spin charge bound
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Twist} {x y z u : ℂ}
variable {v : Full L H K}
open JetSeries Radial

variable {r R : ℝ}

theorem probe_norm (t : Twist) (c : Cell L H) (p : SiteId L H) (w : ℂ) :
    ‖probe L H t (w+pos (loc c)) p‖ = envelopeAt (small w) * contactScale *
      ‖Box.entry t (Bose.profile p.2 w) c p.1‖ := by
  have hx : 0 ≤ contactScale := by unfold contactScale; positivity
  rw [probe,assay_centre,norm_mul,norm_mul,norm_mul,norm_multiplier,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (env_pos _),
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx]
  have he : envelopeAt (small (w+pos (loc c))) *
      exp (‖w+pos (loc c)‖^2/4 - ‖w‖^2/4) = envelopeAt (small w) := by
    rw [envelopeAt,envelopeAt,norm_small,norm_small,← exp_add]
    congr 1
    ring
  rw [← he]; ring

theorem probe_disc (h : DecayRate r) (R : ℝ) :
    ∃ C ≥ (1:ℝ), ∀ (L H : ℕ) [NeZero L] [NeZero H] (t : Twist)
      (c : Cell L H) (w : ℂ), ‖w‖ ≤ R →
        Rooted (r/2) C c (probe L H t (w+pos (loc c))) := by
  obtain ⟨C,hC,hf⟩ := h.profile R
  have hx : 0 ≤ contactScale := by unfold contactScale; positivity
  refine ⟨1 + contactScale*C,le_add_of_nonneg_right (by positivity),
    fun L H _ _ t c w hw p => ?_⟩
  rw [probe_norm]
  have he : envelopeAt (small w) ≤ 1 :=
    exp_le_one_iff.mpr (by have := sq_nonneg ‖small w‖; linarith)
  have hi := entry_decay h.pos.le (hf p.2 w hw) t c p.1
  refine (mul_le_mul (mul_le_mul_of_nonneg_right he hx) hi (norm_nonneg _) (by positivity)).trans ?_
  linarith only [decay_pos (r/2) c p.1]

def sampleExtent := (∑ α : Fin 2, ‖subsite α‖) + 3 * Frame.span 1 1

theorem localized : ∃ P, Localized P := by
  obtain ⟨r,h⟩ := some_decay
  obtain ⟨C,hC,hg⟩ := probe_disc h sampleExtent
  have hr := h.pos
  refine ⟨⟨r/4,C,by positivity,hC⟩,fun L H _ _ t i z hz u hu => ?_⟩
  have hw : ‖subsite i.2 + z + u‖ ≤ sampleExtent := by
    have hb := single_le_sum (f:=fun α => ‖subsite α‖) (fun _ _ => norm_nonneg _) (mem_univ i.2)
    unfold sampleExtent
    linarith only [hb,hz,patch_size hu,norm_add_le (subsite i.2) z,norm_add_le (subsite i.2+z) u]
  change Rooted (2*(r/4)) C _ _
  rw [show 2*(r/4) = r/2 by ring,show Bose.tile i+z+u = subsite i.2+z+u+pos (loc i.1) by
    unfold Bose.tile; abel]
  exact hg L H t i.1 _ hw

theorem spin_charge :
    ∃ s ∈ Set.Ioo (0:ℝ) (1/1000), ∃ m₀ : ℕ, ∀ (L H : ℕ) [NeZero L] [NeZero H],
      m₀ ≤ L → m₀ ≤ H → ∀ N : ℕ, L*H = 2*N → 2 ≤ N →
        ∀ t : Twist, ∀ ψ : Space L H, 0 ≤ spinCost t ψ + s*signed N ψ :=
  charge_of_local localized.choose_spec

end FCI.Bose.Canonical
