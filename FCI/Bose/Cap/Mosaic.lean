module

public import FCI.Bose.Cap.Light

/-!
# Tiling both variables of the Gaussian-weighted double contact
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

omit [NeZero L] [NeZero H] in
theorem wrap_move (L H : ℕ) (b : ℝ) (x : ℂ) (j : Site) :
    wrapped L H b (x+Canonical.wind L H j) = wrapped L H b x := by
  rw [Canonical.wrapped,Canonical.wrapped,← (Equiv.addLeft j).tsum_eq
    (fun k => bell b (x+Canonical.wind L H k))]
  simp only [Equiv.coe_addLeft,map_add,add_assoc]

theorem window_cont (L H : ℕ) [NeZero L] [NeZero H] :
    Continuous (Function.uncurry (windowAt L H)) :=
  continuous_const.mul ((wrapped_cont L H (show (0:ℝ)<1/8192 by norm_num)).comp
    (small_cont.comp (continuous_snd.sub continuous_fst)))

omit [NeZero L] [NeZero H] in
theorem window_move (L H : ℕ) (x y : ℂ) (j : Site) :
    windowAt L H x (y+periods (2*L) H j) = windowAt L H x y := by
  rw [windowAt,windowAt,add_sub_right_comm,small_add]
  exact congrArg (_*·) (wrap_move L H _ _ j)

omit [NeZero L] [NeZero H] in
theorem window_shift (L H : ℕ) (x y : ℂ) (j : Site) :
    windowAt L H (x+periods (2*L) H j) y = windowAt L H x y := by
  rw [windowAt,windowAt,show y-(x+periods (2*L) H j) = y-x+periods (2*L) H (-j) by
    rw [map_neg]; abel,small_add]
  exact congrArg (_*·) (wrap_move L H _ _ (-j))

def portionAt (t : Twist) (v : Full L H K) (x : ℂ) (j : SiteId L H) :=
  weight * ∫ z in Canonical.patch, windowAt L H x (atTile j z) * Canonical.mass t v (atTile j z)

theorem window_row (L H : ℕ) [NeZero L] [NeZero H] (x : ℂ) : Continuous (windowAt L H x) :=
  continuous_const.mul ((wrapped_cont L H (show (0:ℝ)<1/8192 by norm_num)).comp
    (small_cont.comp (continuous_id.sub (continuous_const (y := x)))))

theorem local_tiles (t : Twist) (v : Full L H K) (x : ℂ) :
    localContact t v x = ∑ j, portionAt t v x j := by
  have he := mosaic_shift (L:=L) (H:=H) (fun y => windowAt L H x y * Canonical.mass t v y)
    ((window_row L H x).mul (mass_cont t v)) (fun y j => by rw [window_move,mass_move]) 0
  simp only [add_zero] at he
  rw [local_folding,he,mul_sum]
  rfl

end FCI.Bose.Cap
