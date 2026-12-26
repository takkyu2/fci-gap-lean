module

public import FCI.Bose.Canonical.Locate

/-!
# Recovery of the peak mass from the drift of a one-site removal test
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
variable {w : Full L H K} {p : ℂ → ℝ} {s a b : ℝ} {N : ℕ}
open Screen
variable {hp : Mild p} {D : ℝ} {P : Envelope} {f : Cell L H → ℝ} {c : Cell L H}
variable [NeZero L] [NeZero H]

def RootSamples (L H : ℕ) [NeZero L] [NeZero H] (t : Twist) (P : Envelope) :=
  ∀ (i : SiteId L H) (z : ℂ), ‖z‖ ≤ Frame.span 1 1 → ∀ u ∈ patch,
    Rooted (2*P.r) P.C i.1 (probe L H t (Bose.tile i+z+u))

def outflow (t : Twist) (p : ℂ → ℝ) (v : Full L H K) (f : Cell L H → ℝ) (y : ℂ) :=
  p y * dissipation t v f y

omit [NeZero L] [NeZero H] in
theorem outflow_cont (hp : Mild p) (t : Twist) (v : Full L H K) (f : Cell L H → ℝ) :
    Continuous (outflow t p v f) := hp.cont.mul (dissipation_cont t v f)

theorem Ceiling.at_anchor (hd : Ceiling θ v D) (hs : Sampled L H θ)
    (hv : Below n v) (hk : n < K) (hq : Vacant θ v) (hp : Mild p)
    (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) (hg : Rooted (2*P.r) P.C c (probe L H θ y)) :
    (f c)^2 / 4 * mass θ v y ≤
      outflow θ p v f y + expense P * fee P.r f c * (‖v‖^2+D) := by
  have h0 : 0 ≤ expense P * fee P.r f c * (‖v‖^2+D) :=
    mul_nonneg (mul_nonneg (expense_nn _) (fee_nn ..)) (add_nonneg (sq_nonneg _) hd.nn)
  have h1 := mul_le_mul_of_nonneg_left (hp.low y)
    (mul_nonneg (sq_nonneg (f c)) (show 0 ≤ mass θ v y from sq_nonneg _))
  have he := mul_le_mul_of_nonneg_left (hd.gradient hs hv hk hq hf hg) (hp.nn y)
  unfold outflow
  linarith only [he,h1,mul_le_of_le_one_left h0 (hp.high y)]

theorem Ceiling.by_cell (hd : Ceiling θ v D) (hs : Sampled L H θ)
    (hv : Below n v) (hk : n < K) (hq : Vacant θ v) (hp : Mild p)
    (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) (hg : RootSamples L H θ P)
    (i : SiteId L H) (hz : ‖z‖ ≤ Frame.span 1 1) :
    (f i.1)^2 / 4 * (∫ u in patch, mass θ v (Bose.tile i+z+u)) ≤
      (∫ u in patch, outflow θ p v f (Bose.tile i+z+u)) +
        π * (expense P * fee P.r f i.1 * (‖v‖^2+D)) := by
  have hu : volume.real patch = π := by simpa [patch] using Frame.area 1 1 corner
  have he (F : ℂ → ℝ) (hc : Continuous F) :
      IntegrableOn (fun u => F (Bose.tile i+z+u)) patch :=
    (hc.comp (continuous_const.add continuous_id)).continuousOn.integrableOn_compact (compact_tile ..)
  rw [← integral_const_mul,← hu,← smul_eq_mul,← setIntegral_const]
  have hi := he _ (outflow_cont hp θ v f)
  have hj : IntegrableOn (fun _ : ℂ => expense P * fee P.r f i.1 * (‖v‖^2+D)) patch :=
    continuous_const.continuousOn.integrableOn_compact (compact_tile ..)
  rw [← integral_add hi hj]
  exact setIntegral_mono_on ((he _ (mass_cont θ v)).const_mul _) (hi.add hj)
    (compact_tile ..).measurableSet fun u hu => hd.at_anchor hs hv hk hq hp hf (hg i z hz u hu)

end FCI.Bose.Canonical
