module

public import FCI.Bose.Cap.Single

/-!
# Exponential tail controlled by the norm of the state after the first detection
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

def tailC (P : Envelope) (c : ℕ) := windowC * (P.M^2*c)^2

def tail (P : Envelope) (c : ℕ) (R : ℝ) :=
  tailC P c * exp (-(1/2)*R) * (2*volumeSum (1/2))

theorem tailC_nn (P : Envelope) (c : ℕ) : 0 ≤ tailC P c :=
  mul_nonneg windowC_nn (sq_nonneg _)

theorem Fit.off_portion (h : Fit P L H t) (hv : Limited c v) (hc : 1 ≤ c)
    (i j : SiteId L H) (hx : x ∈ Canonical.patch) (he : R < sep j.1 i.1) :
    portionAt t v (atTile i x) j ≤
    tailC P c * exp (-(1/2)*R) * ‖v‖^2 * Box.decay (1/2) j.1 i.1 := by
  have hh := windowC_nn
  have hb := decay_cut (by norm_num : (0:ℝ) ≤ 1/2) he
  rw [show 2*((1:ℝ)/2) = 1 by norm_num] at hb
  refine (weighted_portion t v (atTile i x) j (fun z hz => window_bound i j hx hz)).trans ?_
  rw [show Box.decay 1 i.1 j.1 = Box.decay 1 j.1 i.1 by rw [Box.decay,Box.decay,sep_symm]]
  refine (mul_le_mul_of_nonneg_left (h.portion_le hv hc j)
    (mul_nonneg hh (decay_pos ..).le)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hh) (by positivity)).trans_eq ?_
  unfold tailC
  ring

theorem Fit.local_cut (h : Fit P L H t) (hv : Limited c v) (hc : 1 ≤ c)
    (hw : ∀ z, 99/100 * Canonical.wrapped L H (1/8192) z ≤ 1)
    (i : SiteId L H) (hx : x ∈ Canonical.patch) (R : ℝ) :
    localContact t v (atTile i x) ≤ selected (fun j => farAt R j.1 i.1) t v +
      tail P c R * ‖v‖^2 := by
  have hh := tailC_nn P c
  rw [local_tiles,selected,tail,mul_right_comm _ (2*volumeSum _)]
  refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left
    (sum_back (by norm_num : (0:ℝ)<1/2) i.1) (by positivity)) _)
  rw [mul_sum,←sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  split
  next he =>
    rw [zero_add]
    exact h.off_portion hv hc i j hx ((far_iff ..).mp he)
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity) (decay_pos ..).le)
  exact (weighted_portion _ _ _ _ (fun z _ => hw _)).trans_eq (one_mul _)

end FCI.Bose.Cap
