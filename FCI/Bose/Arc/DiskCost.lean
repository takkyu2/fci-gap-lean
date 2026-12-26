module

public import FCI.Bose.Arc.Pulse

/-!
# Lower bound via a fixed integration disk for every moving cell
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
variable {a : Site} {m b : Bool} {R : ℝ}
open Windows
variable {p : Plan L H} {d : ℝ} {i j : Index L H}
variable {X : Lift L H} {D : Drop L H} {b' : Bool}
open JetSeries Radial
variable {ψ φ : Double L H}

def extent (a : Site) := 2 + 2 * Frame.span 1 1 + ‖pos a‖
def disk (a : Site) := Metric.closedBall (0:ℂ) (extent a)

theorem extent_pos (a : Site) : 0 < extent a := by
  have ht := Frame.span_pos 1 1
  unfold extent
  positivity

theorem disk_compact (a : Site) : IsCompact (disk a) := isCompact_closedBall _ _

theorem disk_bound {z : ℂ} (hz : z ∈ disk a) : ‖z‖ ≤ extent a := by
  simpa only [disk,Metric.mem_closedBall,dist_zero_right] using hz

omit [NeZero L] [NeZero H] in
theorem anchor_patch (p : Plan L H) (a : Site) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (i : Index L H) {u : ℂ} (hu : u ∈ patch) :
    Bose.tile i + u - p.anchor a s i ∈ disk a := by
  have hh : ‖p.drift a s i.1‖ ≤ ‖pos a‖ := by
    unfold Plan.drift
    split
    · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hs.2
    rw [norm_zero]; exact norm_nonneg _
  rw [disk,Metric.mem_closedBall,dist_zero_right,Plan.anchor,Bose.tile,
    show subsite i.2 + pos (loc i.1) + u - (pos (loc i.1)+p.drift a s i.1) =
      subsite i.2 + u - p.drift a s i.1 by abel]
  exact (norm_sub_le ..).trans (add_le_add ((norm_add_le ..).trans
    (add_le_add (Net.subsite_norm _) (patch_size hu))) hh)

omit [NeZero L] [NeZero H] in
theorem patch_domination (p : Plan L H) (a : Site) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (i : Index L H) {F : ℂ → ℝ} (hc : Continuous F) (hp : ∀ u, 0 ≤ F u) :
    (∫ u in patch, F (Bose.tile i+u)) ≤ ∫ z in disk a, F (z+p.anchor a s i) := by
  let w := Bose.tile i - p.anchor a s i
  rw [← (measurePreserving_add_right volume w).setIntegral_preimage_emb
    (Homeomorph.addRight _).measurableEmbedding (fun z => F (z+p.anchor a s i)) (disk a)]
  have he (x : ℂ) : x + w + p.anchor a s i = Bose.tile i + x := by unfold w; abel
  simp only [he]
  refine setIntegral_mono_set ?_ (Eventually.of_forall fun u => hp _) ?_
  · have hk : IsCompact ((fun x => x + w) ⁻¹' disk a) := by
      rw [show (fun x => x + w) ⁻¹' disk a = (fun x => x - w) '' disk a by
        ext x; exact ⟨fun hx => ⟨x+w,hx,add_sub_cancel_right ..⟩,
          by rintro ⟨y,hy,rfl⟩; change y-w+w ∈ disk a; rwa [sub_add_cancel]⟩]
      exact (disk_compact a).image (continuous_id.sub continuous_const)
    exact (hc.comp (continuous_const.add continuous_id)).continuousOn.integrableOn_compact hk
  · refine Eventually.of_forall fun x hx => ?_
    change x+w ∈ disk a
    rw [show x+w = Bose.tile i+x-p.anchor a s i by unfold w; abel]
    exact anchor_patch p a hs i hx

def Plan.diskCost (p : Plan L H) (a : Site) (s : ℝ) (ψ : Double L H) :=
  weight * (∑ i : Index L H, ∫ z in disk a, ‖p.pulse a s i z ψ‖^2) +
    Fock.energy (hop (p.high a s)) ψ

theorem Safe.cost_le (h : Safe a p B) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (ψ : Double L H) :
    chargeCost p.t (p.frame a s) (p.dual a s) ψ ≤ p.diskCost a s ψ := by
  obtain ⟨hc,he⟩ := (h.line s hs).mosaic ψ
  unfold chargeCost Plan.diskCost Plan.dual
  rw [he]
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ weight_pos.le
  refine sum_le_sum fun i _ => ?_
  simp only [h.pulse_norm,Plan.dual]
  exact patch_domination p a hs i hc fun _ => sq_nonneg _

theorem Safe.gap (h : Safe a p B) (hs : s ∈ Set.Icc (0:ℝ) 1) (ψ : Double L H) :
    ∃ φ, Grounded p.t (p.frame a s) (p.dual a s) φ ∧
      1/25 * ‖ψ-φ‖^2 ≤ p.diskCost a s ψ := by
  obtain ⟨φ,hφ,he⟩ := (h.line _ hs).bound ψ
  exact ⟨φ,hφ,he.trans (h.cost_le hs ψ)⟩

end FCI.Bose.Canonical.Arc
