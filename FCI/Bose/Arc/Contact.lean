module

public import FCI.Bose.Arc.Jets

/-!
# The contact square and periodic density on two spin layers
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical.Arc

section
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Panel L H} {x y z u : ℂ}
variable {v : Full L H K}

def row (L H K : ℕ) (θ : Panel L H) (x : ℂ) : Act (SiteId L H) K :=
  mode K (probe L H θ x)

def hitAt (L H K : ℕ) (θ : Panel L H) (x : ℂ) : Act (SiteId L H) K :=
  pair K (probe L H θ x)

def removed (θ : Panel L H) (v : Full L H K) (x : ℂ) := hitAt L H K θ x v

def contact (θ : Panel L H) (v : Full L H K) := weight * ∫ x in dom L H, ‖removed θ v x‖^2

def twiceHit (θ : Panel L H) (v : Full L H K) := weight * ∫ x in dom L H, contact θ (removed θ v x)

def fullOp (θ : Panel L H) (v : Full L H K) := energy (dom L H) (probe L H θ) v

def pairCost (θ : Panel L H) (v : Full L H K) := bracket (dom L H) (overlap (basis L H θ) (removed θ v))

def singleCost (θ : Panel L H) (v : Full L H K) :=
  bracket (dom L H) (exchange (basis L H θ) (probe L H θ) (removed θ v))

@[fun_prop] theorem removed_cont (θ : Panel L H) (v : Full L H K) :
    Continuous (removed θ v) := continuous_pair (probe_cont L H θ) continuous_const

theorem contact_nn (θ : Panel L H) (v : Full L H K) : 0 ≤ contact θ v :=
  mul_nonneg weight_pos.le (setIntegral_nonneg (compact_dom ..).measurableSet
    fun _ _ => sq_nonneg _)

theorem twice_nn (θ : Panel L H) (v : Full L H K) : 0 ≤ twiceHit θ v :=
  mul_nonneg weight_pos.le (setIntegral_nonneg (compact_dom ..).measurableSet
    fun _ _ => contact_nn ..)

theorem double_eq (θ : Panel L H) (v : Full L H K) :
    bracket (dom L H) (product (probe L H θ) (removed θ v)) = twiceHit θ v := by
  have he (p : ℂ × ℂ) :
      product (probe L H θ) (removed θ v) p =
        ((‖removed θ (removed θ v p.1) p.2‖^2:ℝ):ℂ) := by
    unfold product removed hitAt
    rw [pair_pair _ _ v,inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
    rfl
  rw [bracket,setIntegral_prod _ ((product_cont (probe_cont L H θ)
    (removed_cont θ v)).continuousOn.integrableOn_compact ((compact_dom L H).prod (compact_dom L H)))]
  simp only [he,integral_complex_ofReal,Complex.ofReal_re,twiceHit,contact,integral_const_mul]
  ring

theorem damped_square [NeZero L] [NeZero H] (θ : Panel L H) (hv : Below n v) (hn : n+1 < K) :
    twiceHit θ v + 58/100 * pairCost θ v + 79/100 * singleCost θ v ≤ ‖fullOp θ v‖^2 := by
  rw [← double_eq]
  exact square_families (compact_dom ..) (window L H θ) (probe_cont ..)
    (removed_cont θ v) (fun x => hv.hit (probe L H θ x)) hn
end

section
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Panel L H} {x y z u : ℂ}
variable {v : Full L H K}
open JetSeries Radial

variable (t : Panel L H) (v : Full L H K)

def mass (t : Panel L H) (v : Full L H K) (x : ℂ) := ‖removed t v x‖^2

theorem mass_cont : Continuous (mass t v) := (removed_cont t v).norm.pow _

theorem mass_int : IntegrableOn (mass t v) (dom L H) :=
  (mass_cont ..).continuousOn.integrableOn_compact (compact_dom ..)

theorem probe_move (L H : ℕ) (t : Panel L H) (x : ℂ) (j : Site) :
    probe L H t (x+periods (2*L) H j) = windPhase L H t j (small x) • probe L H t x := by
  funext i
  rw [Pi.smul_apply,smul_eq_mul,probe,probe,small_add,windPhase,mult,large_small,
    show small (periods (2*L) H j) = wind L H j by rfl,periods_pos,assay_turn]
  have hn := Complex.ofReal_ne_zero.mpr (env_pos (small x)).ne'
  field_simp

theorem basis_move (L H : ℕ) (t : Panel L H) (x : ℂ) (j : Site) :
    basis L H t (x+periods (2*L) H j) = windPhase L H t j (small x) • basis L H t x := by
  funext i
  have h := (t.sheet i).rule x j
  rw [offset] at h
  rw [Pi.smul_apply,smul_eq_mul,basis,basis,small_add,windPhase,mult,large_small,
    show small (periods (2*L) H j) = wind L H j by rfl,periods_pos,h]
  have hn := Complex.ofReal_ne_zero.mpr (env_pos (small x)).ne'
  field_simp

theorem removed_move (x : ℂ) (j : Site) :
    removed t v (x+periods (2*L) H j) = windPhase L H t j (small x)^2 • removed t v x := by
  rw [removed,hitAt,pair_apply,probe_move,mode_scale,LinearMap.smul_apply,LinearMap.smul_apply,
    map_smul,removed,hitAt,pair_apply,sq,mul_smul]
  simp only [smul_smul]
  congr 1
  ring

theorem mass_move (x : ℂ) (j : Site) : mass t v (x+periods (2*L) H j) = mass t v x := by
  rw [mass,removed_move,norm_smul,norm_pow,wind_norm,one_pow,one_mul,mass]

variable [NeZero L] [NeZero H]

theorem bound_removed : ∃ M : ℝ, 0 ≤ M ∧ ∀ z, ‖removed t v z‖ ≤ M := by
  refine periodic_bound (2*L) H (removed_cont t v).norm (fun z j => ?_)
  rw [removed_move,norm_smul,norm_pow,wind_norm,one_pow,one_mul]
end

section
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Panel L H} {x y z u : ℂ}
variable {v : Full L H K}
open JetSeries Radial

def cx (L H K : ℕ) (t : Panel L H) (z : ℂ) := mode K (fun i : SiteId L H => physical t i z)

def bx (L H K : ℕ) (t : Panel L H) (z : ℂ) := pair K (fun i : SiteId L H => physical t i z)

theorem bx_eq (t : Panel L H) (z : ℂ) (v : Full L H K) :
    bx L H K t z v = (coeff:ℂ) • cx L H K t z (cx L H K t z v) := rfl

theorem cx_turn (t : Panel L H) (z : ℂ) (j : Site) :
    cx L H K t (z+wind L H j) = mult t L H j z • cx L H K t z := by
  rw [cx,cx,← mode_scale]
  congr 1
  funext i
  rw [Pi.smul_apply,smul_eq_mul,physical,large_add,wind_large,periods_pos,assay_turn,
    physical,mult,mul_left_comm]

theorem bx_turn (t : Panel L H) (z : ℂ) (j : Site) (v : Full L H K) :
    bx L H K t (z+wind L H j) v = mult t L H j z ^ 2 • bx L H K t z v := by
  simp only [bx_eq,cx_turn,LinearMap.smul_apply,map_smul,smul_smul,sq]
  congr 1
  ring

theorem cx_diff (L H K : ℕ) (t : Panel L H) :
    Differentiable ℂ (fun z => LinearMap.toContinuousLinearMap (cx L H K t z)) := by
  simp only [cx,mode,map_sum,map_smul]
  exact Differentiable.fun_sum fun i _ => (physical_diff t i).smul_const _

theorem cx_dyn (t : Panel L H) {f : ℂ → ℂ} {w : ℂ → Full L H K}
    (hf : Differentiable ℂ f) (hw : Differentiable ℂ w) :
    Differentiable ℂ (fun x => cx L H K t (f x) (w x)) :=
  ((cx_diff L H K t).comp hf).clm_apply hw

theorem bx_diff (t : Panel L H) (v : Full L H K) :
    Differentiable ℂ (fun x => bx L H K t x v) :=
  (cx_dyn t differentiable_id (cx_dyn t differentiable_id (differentiable_const v))).const_smul _

theorem row_eq (t : Panel L H) (x : ℂ) :
    row L H K t x = (envelopeAt (small x):ℂ) • cx L H K t (small x) := by
  rw [row,cx,← mode_scale]
  congr 1
  funext i
  rw [Pi.smul_apply,smul_eq_mul,probe,physical,large_small]

theorem removed_eq (t : Panel L H) (v : Full L H K) (x : ℂ) :
    removed t v x = (envelopeAt (small x):ℂ)^2 • bx L H K t (small x) v := by
  change (coeff:ℂ) • row L H K t x (row L H K t x v) = _
  rw [row_eq,LinearMap.smul_apply,LinearMap.smul_apply,map_smul,bx_eq]
  simp only [smul_smul,sq]
  congr 1
  ring
end

end FCI.Bose.Canonical.Arc
