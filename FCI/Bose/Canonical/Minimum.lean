module

public import FCI.Bose.Canonical.Tilt
public import FCI.Bose.Canonical.Drift

/-!
# One-boson removal at a tilted minimum and the exclusion of upper-band particles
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
open Matrix
variable {hp : Mild p}

def drain (t : Twist) (p : ℂ → ℝ) (v : Full L H K) (g : SiteId L H → ℂ) :=
  weight * ∫ x in dom L H, p x * drift (probe L H t x) g v

theorem drift_cont (t : Twist) (v : Full L H K) (g : SiteId L H → ℂ) :
    Continuous (fun x => drift (probe L H t x) g v) :=
  (Complex.continuous_re.comp ((removed_cont t (density K g v)).inner (𝕜:=ℂ)
    (removed_cont t v))).sub (mass_cont t (mode K g v))

theorem density_graded (hp : Mild p) (t : Twist) (v : Full L H K) (g : SiteId L H → ℂ) :
    drain t p v g = ip (density K g v) (gradedOp L H K t hp v) - graded t p (mode K g v) := by
  have hi := (hp.cont.mul (Complex.continuous_re.comp
    ((removed_cont t (density K g v)).inner (𝕜:=ℂ) (removed_cont t v)))).continuousOn.integrableOn_compact
      (μ:=volume) (compact_dom L H)
  have hj := (hp.cont.mul (mass_cont t (mode K g v))).continuousOn.integrableOn_compact
    (μ:=volume) (compact_dom L H)
  change IntegrableOn (fun x => p x * ip (removed t (density K g v) x) (removed t v x))
    (dom L H) at hi
  change IntegrableOn (fun x => p x * mass t (mode K g v) x) (dom L H) at hj
  rw [graded_ip,graded,← mul_sub,← integral_sub hi hj]
  simp only [drain,drift,mul_sub,removed,hitAt,mass,ip]

variable [NeZero L] [NeZero H]

theorem Least.test (h : Least θ hp n s a v) (hk : n+2 < K) (g : SiteId L H → ℂ) :
    drain θ p v g + ip (mode K g v) (mode K (g ᵥ* upper L H θ) v) ≤ s * ‖mode K g v‖^2 := by
  have he := tilted_ip θ hp s v (density K g v)
  rw [h.eigen,ip_right,density_ip,density_number (upper_proj θ) g h.below hk,
    density_total g h.below hk] at he
  have hb := h.floor _ (h.below.mode g)
  rw [balance] at hb
  rw [density_graded hp]
  linarith only [he,hb]

theorem Least.vacant (h : Least θ hp n s a v) (hk : n+2 < K) (hs : s < 1) : Vacant θ v := by
  intro i
  let Q := upper L H θ
  have he : Q i ᵥ* upper L H θ = Q i := congrFun (upper_proj θ).idem i
  have hz (x : ℂ) : kernel (probe L H θ x) (Q i) = 0 := by
    have hu := probe_upper L H θ x
    rw [← (upper_proj θ).symm] at hu
    simpa only [kernel,vecMul,dotProduct,conjTranspose_apply,starRingEnd_apply,Pi.zero_apply,Q]
      using congrFun hu i
  have hh : drain θ p v (Q i) = 0 := by
    simp only [drain,drift_eq _ _ h.below hk,hz,zero_smul,smul_zero,ip,inner_zero_left,
      Complex.zero_re,mul_zero,integral_zero]
  have hl := h.test hk (Q i)
  rw [he,hh,ip_self,zero_add] at hl
  by_contra hn
  exact (mul_lt_of_lt_one_left (sq_pos_of_pos (norm_pos_iff.mpr hn)) hs).not_ge hl

end FCI.Bose.Canonical
