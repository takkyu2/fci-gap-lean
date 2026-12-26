module

public import FCI.Bose.Loss.Screen

/-!
# A screen erases the central disk and leaves the energy of distant detectors
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Loss
open Box Canonical Cap Hol
variable {L H K k n : ℕ} [NeZero L] [NeZero H] {P : Envelope} {t : Twist}
    {f : Cell L H → ℝ} {x y : Cell L H} {S : Finset (SiteId L H)}
    {r R ε : ℝ} {i j : SiteId L H} {v : Full L H K}
open Screen
variable {a : ℝ} {G : Grid L H k t}

structure Wash (K : ℕ) (f : Cell L H → ℝ) (S : Finset (SiteId L H)) (y : Cell L H) (R : ℝ)
    extends Bank K S (transmit f) where
  range : ∀ x, f x ∈ Set.Icc (0:ℝ) 1
  covers : Covers S (transmit f)
  full : ∀ x, sep x y ≤ R → f x = 1

theorem Wash.erase (p : Wash K f S y R) (h : sep i.1 y ≤ R) (u : p.I)
    (a : ℝ) (v : Full L H K) : mark K i (gate a) (p.op u v) = 0 := by
  have he : transmit f i = 0 := by simp [transmit,p.full _ h]
  have hi : i ∈ S := by
    by_contra hh
    linarith only [he,p.covers i hh]
  exact p.reset u i hi he a v

theorem Wash.mark (p : Wash K f S y R) (i : SiteId L H) (a : ℝ) (v : Full L H K) :
    ∑ u, ‖Cap.mark K i (gate a) (p.op u v)‖^2 ≤
      remote (farAt R i.1 y) (Cap.mark K i (gate a) v) := by
  unfold remote
  split
  · exact p.cost i a v
  next h =>
    have he : sep i.1 y ≤ R := le_of_not_gt (mt (far_iff ..).mpr h)
    simp [p.erase he]

theorem Wash.row (p : Wash K f S y R) (hK : 1 ≤ K) {b : SiteId L H → ℂ}
    (hb : Rooted (2*P.r) P.C x b) (double : Bool) (v : Full L H K) :
    ∑ u, ‖detect K (expand double b) (p.op u v)‖^2 ≤
      remote (farAt R x y) (detect K (expand double b) v) + expense K P*Screen.fee P.r f x*‖v‖^2 := by
  rw [p.hits p.covers]
  refine (fading hK p.range hb double v).trans (add_le_add_left ?_ _)
  unfold remote
  split
  · exact mul_le_of_le_one_left (sq_nonneg _) (sub_le_self _ (sq_nonneg _))
  next h =>
    rw [p.full x (le_of_not_gt (mt (far_iff ..).mpr h)),one_pow,sub_self,zero_mul]

end FCI.Bose.Loss
