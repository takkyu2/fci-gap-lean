module

public import FCI.Bose.Canonical.Short
public import FCI.ExchangeIntegral

/-!
# Positive moments with one or two spectators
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

variable (t : Twist) (v : Full L H K)

def quadDen (x u s : ℂ) :=
  ‖row L H K t (x+large u) (row L H K t (x+large s) (removed t v x))‖^2

def quadMean (u s : ℂ) := weight * ∫ x in dom L H, quadDen t v x u s

def dblDen (x u : ℂ) := mass t (removed t v x) (x+large u)
def dblMean (u : ℂ) := weight * ∫ x in dom L H, dblDen t v x u

def fourth := ∫ u, countWeight u * ∫ s, countWeight s * quadMean t v u s
def counted := ∫ u, countWeight u * dblMean t v u

def nearWeight (u : ℂ) := 99/100 * 2 * weight * bell (1/8192) u
def near := ∫ u, nearWeight u * dblMean t v u

theorem quadDen_cont : Continuous (fun p : (ℂ × ℂ) × ℂ => quadDen t v p.2 p.1.1 p.1.2) := by
  simp only [quadDen,row,mode,LinearMap.sum_apply,LinearMap.smul_apply]
  fun_prop

theorem quadMean_cont : Continuous (Function.uncurry (quadMean t v)) := by
  have h := continuous_parametric_integral_of_continuous (μ := volume)
    (f := fun (p : ℂ × ℂ) x => quadDen t v x p.1 p.2) (quadDen_cont t v) (compact_dom L H)
  exact (continuous_const (y := weight)).mul h

theorem dblDen_eq (x u : ℂ) : dblDen t v x u = quadDen t v x u u / 2 := by
  rw [dblDen,mass,removed,hitAt,pair_hit]
  rfl

theorem dblDen_cont : Continuous (Function.uncurry (dblDen t v)) := by
  change Continuous (fun p : ℂ × ℂ => dblDen t v p.1 p.2)
  simp only [dblDen_eq]
  exact ((quadDen_cont t v).comp ((continuous_snd.prodMk continuous_snd).prodMk
    continuous_fst)).div_const _

theorem dblMean_eq (u : ℂ) : dblMean t v u = quadMean t v u u / 2 := by
  simp only [dblMean,quadMean,dblDen_eq,integral_div]
  ring

theorem dblMean_cont : Continuous (dblMean t v) := by
  simp only [funext (dblMean_eq t v)]
  exact ((quadMean_cont t v).comp (continuous_id.prodMk continuous_id)).div_const _

theorem quadMean_nn (u s : ℂ) : 0 ≤ quadMean t v u s :=
  mul_nonneg weight_pos.le (integral_nonneg fun _ => sq_nonneg _)

theorem dblMean_nn (u : ℂ) : 0 ≤ dblMean t v u :=
  mul_nonneg weight_pos.le (integral_nonneg fun _ => sq_nonneg _)

theorem dbl_int (u : ℂ) : IntegrableOn (fun x => dblDen t v x u) (dom L H) :=
  ((dblDen_cont t v).comp (continuous_id.prodMk (continuous_const (y := u)))).continuousOn.integrableOn_compact
    (compact_dom ..)

theorem quad_int (u s : ℂ) : IntegrableOn (fun x => quadDen t v x u s) (dom L H) :=
  ((quadDen_cont t v).comp ((continuous_const (y := (u,s))).prodMk continuous_id)).continuousOn.integrableOn_compact
    (compact_dom ..)

theorem quadMean_bound [NeZero L] [NeZero H] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u s, quadMean t v u s ≤ C := by
  obtain ⟨M,hM,h⟩ := row_bound t L H K
  refine ⟨M^4 * contact t v, mul_nonneg (by positivity) (contact_nn ..), fun u s => ?_⟩
  rw [quadMean,contact,mul_left_comm (M^4)]
  apply mul_le_mul_of_nonneg_left _ weight_pos.le
  rw [← integral_const_mul]
  apply integral_mono (quad_int t v u s) ((mass_int t v).const_mul _)
  intro x
  have hh := (h (x+large u) _).trans (mul_le_mul_of_nonneg_left
    (h (x+large s) (removed t v x)) hM)
  refine (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans_eq ?_
  simp only [mass]
  ring

end FCI.Bose.Canonical
