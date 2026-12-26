module

public import FCI.Bose.Canonical.CellDrift

/-!
# Summing a removal test at a variational minimum over all orbital tiles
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

def fluxCost (t : Twist) (p : ℂ → ℝ) (v : Full L H K) (f : Cell L H → ℝ) :=
  weight * ∫ y in dom L H, outflow t p v f y

omit [NeZero L] [NeZero H] in
theorem flux_sum (hp : Mild p) (t : Twist) (v : Full L H K) (f : Cell L H → ℝ) :
    fluxCost t p v f = ∑ i : SiteId L H, (f i.1)^2 * drain t p v (unitRow i) := by
  have he (y : ℂ) : outflow t p v f y =
      ∑ i : SiteId L H, (f i.1)^2 * (p y * component t v i y) := by
    rw [outflow,dissipation,mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm ..
  have hi (i : SiteId L H) (_ : i ∈ univ) :
      IntegrableOn (fun y => (f i.1)^2 * (p y * component t v i y)) (dom L H) :=
    (continuous_const.mul (hp.cont.mul (drift_cont t v (unitRow i)))).continuousOn.integrableOn_compact
      (compact_dom ..)
  rw [fluxCost,funext he,integral_finsetSum _ hi,mul_sum]
  exact sum_congr rfl fun i _ => by rw [integral_const_mul,mul_left_comm]; rfl

theorem Least.flux_le (h : Least θ hp n s a v) (hk : n+2 < K) (hs : s ∈ Set.Ico (0:ℝ) 1)
    (hd : Ceiling θ v D) (hu : Sampled L H θ) (f : Cell L H → ℝ) :
    fluxCost θ p v f ≤ (∑ i : SiteId L H, (f i.1)^2) * (s * (2 * (‖v‖^2+D))) := by
  rw [flux_sum hp,sum_mul]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((h.site hk hs.2 i).trans
    (mul_le_mul_of_nonneg_left (hd.one hu h.below hk (h.vacant hk hs.2) i) hs.1)) (sq_nonneg _)

theorem Ceiling.flux_ge (hd : Ceiling θ v D) (hu : Sampled L H θ)
    (hv : Below n v) (hk : n < K) (hq : Vacant θ v) (hp : Mild p) (hr : Repeats L H p)
    (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) (hg : RootSamples L H θ P)
    (i : SiteId L H) (hz : ‖z‖ ≤ Frame.span 1 1) (ha : f i.1 = 1) :
    (stake * weight / 36) * mass θ v (Bose.tile i+z) ≤
      fluxCost θ p v f + 2 * expense P * (∑ x, fee P.r f x) * (‖v‖^2+D) := by
  let F := outflow θ p v f
  have hF : Repeats L H F := fun y j => by unfold F; rw [outflow,hr,
    dissipation_periodic θ v f y j,outflow]
  let G := fun i : SiteId L H => (f i.1)^2 / 4 * (∫ u in patch, mass θ v (Bose.tile i+z+u))
  have hn (i : SiteId L H) : 0 ≤ G i :=
    mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
  have ht := (single_le_sum (s:=univ) (f:=G) (fun i _ => hn i) (mem_univ i)).trans
    (sum_le_sum fun j _ => hd.by_cell hu hv hk hq hp hf hg j hz)
  have he : ∑ j : SiteId L H, π * (expense P * fee P.r f j.1 * (‖v‖^2+D)) =
      π * (2 * expense P * (∑ x, fee P.r f x) * (‖v‖^2+D)) := by
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two,sum_add_distrib,← mul_sum,← sum_mul]
    ring
  rw [sum_add_distrib,he,← mosaic_shift F (outflow_cont hp θ v f) hF z] at ht
  simp only [G,ha,one_pow] at ht
  have hw : weight * π = 1 := by rw [weight,div_mul_cancel₀ _ Real.pi_ne_zero]
  rw [fluxCost]
  have hd' := mul_le_mul_of_nonneg_left ht weight_pos.le
  rw [mul_add,mul_left_comm weight π,← mul_assoc π, mul_comm π weight,hw,one_mul] at hd'
  unfold F at hd'
  linarith only [hd',mul_le_mul_of_nonneg_left (peak θ v (Bose.tile i+z)) weight_pos.le]

end FCI.Bose.Canonical
