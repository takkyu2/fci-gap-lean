module

public import FCI.Bose.Canonical.Weakening

/-!
# A local change of the contact coefficient on the full canonical space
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

def graded (t : Twist) (p : ℂ → ℝ) (v : Full L H K) :=
  weight * ∫ y in dom L H, p y * mass t v y

def weighted (t : Twist) (p : ℂ → ℝ) (v : Full L H K) (x : ℂ) := (p x : ℂ) • source t v x

variable (t : Twist) (hp : Mild p) (v w : Full L H K)

include hp in
theorem weighted_int : IntegrableOn (weighted t p v) (dom L H) :=
  ((Complex.continuous_ofReal.comp hp.cont).smul
    (continuous_make (probe_cont L H t) (removed_cont t v))).continuousOn.integrableOn_compact
      (compact_dom ..)

def gradedOp (L H K : ℕ) (t : Twist) (hp : Mild p) : Act (SiteId L H) K where
  toFun u := mean (dom L H) (weighted t p u)
  map_add' u v := by
    have h : weighted t p (u+v) = fun x => weighted t p u x + weighted t p v x := by
      funext x; simp only [weighted,source,removed,map_add,smul_add]
    rw [h,mean,integral_add (weighted_int t hp u) (weighted_int t hp v),smul_add]
    rfl
  map_smul' a u := by
    have h : weighted t p (a • u) = fun x => a • weighted t p u x := by
      funext x; simp only [weighted,source,removed,map_smul]; rw [smul_comm]
    rw [h,mean,integral_smul,smul_comm]
    rfl

theorem graded_inner :
    ⟪v,gradedOp L H K t hp w⟫_ℂ =
      (weight:ℂ) * ∫ x in dom L H, (p x:ℂ) * ⟪removed t v x,removed t w x⟫_ℂ := by
  change ⟪v,mean (dom L H) (weighted t p w)⟫_ℂ = _
  rw [mean,inner_smul_right,← integral_inner (weighted_int t hp w) v]
  simp only [weighted,inner_smul_right,source,LinearMap.adjoint_inner_right,removed]

theorem graded_ip :
    ip v (gradedOp L H K t hp w) =
      weight * ∫ x in dom L H, p x * ip (removed t v x) (removed t w x) := by
  rw [ip,graded_inner,Complex.re_ofReal_mul]
  congr 1
  have hi := ((Complex.continuous_ofReal.comp hp.cont).mul
    ((removed_cont t v).inner (𝕜:=ℂ) (removed_cont t w))).continuousOn.integrableOn_compact
      (μ:=volume) (compact_dom L H)
  exact (integral_re hi).symm.trans (integral_congr_ae
    (Eventually.of_forall fun x => Complex.re_ofReal_mul ..))

theorem graded_diag : ip v (gradedOp L H K t hp v) = graded t p v := by
  simp only [graded_ip,ip_self,graded,mass]

theorem graded_symm : (gradedOp L H K t hp).IsSymmetric := by
  intro a b
  rw [← inner_conj_symm,graded_inner,graded_inner,map_mul,Complex.conj_ofReal,← integral_conj]
  simp only [map_mul,Complex.conj_ofReal,inner_conj_symm]

theorem Below.graded (hv : Below (n+2) v) : Below (n+2) (gradedOp L H K t hp v) := by
  change Below (n+2) (mean (dom L H) (weighted t p v))
  apply (slab ..).smul_mem
  intro s hs
  change EuclideanSpace.proj s (∫ x in dom L H, weighted t p v x) = 0
  rw [← ContinuousLinearMap.integral_comp_comm _ (weighted_int t hp v)]
  have he (x : ℂ) : EuclideanSpace.proj s (weighted t p v x) = 0 := by
    have hb : Below (n+2) (source t v x) := by
      rw [source,removed,hitAt,pair_adj]
      exact (slab ..).smul_mem _ (((hv.pair _).adj _).adj _)
    rw [weighted,map_smul,show EuclideanSpace.proj s (source t v x) = 0 from hb s hs,smul_zero]
  simp only [he,integral_zero]

end FCI.Bose.Canonical
