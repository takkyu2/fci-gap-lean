module

public import FCI.Bose.Cap.Mosaic

/-!
# Decomposition of the first hit into finite tiles
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Cap
open Box MeasureTheory Canonical Hol
variable {L H K n m : ℕ} {t s : Twist} {v w : Full L H K}
open _root_.FCI.Frame JetSeries Radial
variable {i j : SiteId L H} {x y : ℂ} {r R : ℝ}
variable [NeZero L] [NeZero H] {P : Envelope} {c : ℕ}

theorem local_cont (t : Twist) (v : Full L H K) :
    Continuous (fun x => localContact t (removed t v x) x) := by
  have hh : Continuous (fun p : ℂ × ℂ =>
      windowAt L H p.1 p.2 * Canonical.mass t (removed t v p.1) p.2) :=
    (window_cont L H).mul ((continuous_pair ((Canonical.probe_cont L H t).comp continuous_snd)
      ((removed_cont t v).comp continuous_fst)).norm.pow 2)
  have h := continuous_parametric_integral_of_continuous (μ := volume)
    (f := fun x y => windowAt L H x y * Canonical.mass t (removed t v x) y) hh (compact_dom L H)
  simp_rw [local_folding]
  exact (continuous_const (y := weight)).mul h

theorem local_move (t : Twist) (v : Full L H K) (x : ℂ) (j : Site) :
    localContact t (removed t v (x+periods (2*L) H j)) (x+periods (2*L) H j) =
      localContact t (removed t v x) x := by
  rw [removed_move,local_folding,local_folding]
  simp only [window_shift,Canonical.mass,removed,map_smul,norm_smul,norm_pow,Canonical.wind_norm,
    one_pow,one_mul]

theorem near_mosaic (t : Twist) (v : Full L H K) :
    Canonical.near t v = ∑ i : SiteId L H, weight * ∫ z in Canonical.patch,
      localContact t (removed t v (atTile i z)) (atTile i z) := by
  have h := mosaic_shift _ (local_cont t v) (local_move t v) 0
  simp only [add_zero] at h
  rw [near_local,h,mul_sum]
  rfl

end FCI.Bose.Cap
