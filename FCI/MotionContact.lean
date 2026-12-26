module

public import FCI.MotionJet
public import FCI.MotionProduct

/-!
# Local estimates at the isometric endpoint for a whole contact and its increment
-/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open Fock _root_.FCI.Frame Jets Harmonic

variable {L H : ℕ}

namespace Motion

open Matrix
variable [NeZero L] [NeZero H] (θ : Twist) (u v z : ℂ)

open MetricPath MetricPath.Control Metric
open Radius (Series Distributed)

namespace Kit
variable (p : Kit) {x : Cell L H} {m B : ℝ} (s : ℝ)

def siteSize := 2/π*(p.jetSize (span 1 1))^4

theorem site_nn : 0 ≤ p.siteSize := by unfold siteSize; positivity

theorem series {A : EndC L H} {C : ℝ} (a : RadialTerms x p.jet 0 C A) :
    Series (fast L H p.positive) x (2/π*C) ((intensity none z:ℂ) • A) := by
  have h := (RadialTerms.series p.jet_pos a).smul (intensity none z:ℂ)
  have he (r) (hr : 0 < r) (he : p.jet/4 = r) :
      Series (fast L H hr) x (‖(intensity none z:ℂ)‖ * C) ((intensity none z:ℂ) • A) := by
    subst r
    exact h
  refine (he _ p.positive (by unfold jet rate; ring)).mono ?_
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (intensity_nn ..)]
  exact mul_le_mul_of_nonneg_right (intensity_le ..) a.nonneg

theorem contact_point (hx : Mesh.Clear x m) (hz : z ∈ tile 1 1 0) :
    Series (fast L H p.positive) x p.siteSize (square (isometryData θ) x z) ∧
    Series (fast L H p.positive) x (toll L H s p.r m * (4*strain v p.r*p.siteSize))
      (square (isometryData (angle L H θ (s*v))) x z - square (isometryData θ) x z) := by
  have hh : ‖z‖ ≤ span 1 1 := by simpa only [dist_zero_right] using tile_dist hz
  let k := toll L H s p.r m * strain v p.r
  have h (i : ℕ) (hi : i ≤ 1) :
      Change x p.jet 1 (p.jetSize (span 1 1)) k (atCell (isometryData θ) x z i)
        (atCell (isometryData (angle L H θ (s*v))) x z i) :=
    ⟨p.jet_row θ z x hh hi,p.jet_row _ z x hh hi,p.changed_jet θ v z s hx hh hi⟩
  have hp := (h 0 (by decide)).mul (h 1 le_rfl)
  obtain ⟨⟨a⟩,_,⟨d⟩⟩ := hp.adj.mul hp
  constructor
  · exact (p.series z a).mono (by unfold siteSize; ring_nf; exact le_rfl)
  rw [MetricPath.square,MetricPath.square,← smul_sub]
  exact (p.series z d).mono (by unfold k siteSize; ring_nf; exact le_rfl)

def piece (θ : Twist) (x : Cell L H) := ∫ z in tile 1 1 0, square (isometryData θ) x z

theorem contact_piece (hx : Mesh.Clear x m) :
    Series (fast L H p.positive) x (π*p.siteSize) (piece θ x) ∧
    Series (fast L H p.positive) x (toll L H s p.r m * (4*π*strain v p.r*p.siteSize))
      (piece (angle L H θ (s*v)) x - piece θ x) := by
  have ha := square_cont (isometryData θ) x
  have hb := square_cont (isometryData (angle L H θ (s*v))) x
  constructor
  · exact integral_series ha (fun z hz => (p.contact_point θ v z s hx hz).1)
  rw [piece,piece,← integral_sub (hb.continuousOn.integrableOn_compact (compact_tile ..))
    (ha.continuousOn.integrableOn_compact (compact_tile ..))]
  exact (integral_series (hb.sub ha) (fun z hz =>
    (p.contact_point θ v z s hx hz).2)).mono (by ring_nf; exact le_rfl)

end Kit

end Motion
end FCI.Box
