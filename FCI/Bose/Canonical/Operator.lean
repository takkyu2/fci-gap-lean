module

public import FCI.Bose.Canonical.Fold

/-!
# The contact operator preserves every sufficiently large number cut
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

variable (t : Twist) (v w : Full L H K)

def source (x : ℂ) := LinearMap.adjoint (hitAt L H K t x) (removed t v x)

theorem source_int : IntegrableOn (source t v) (dom L H) :=
  (continuous_make (probe_cont L H t) (removed_cont t v)).continuousOn.integrableOn_compact
    (compact_dom ..)

def interaction (L H K : ℕ) (t : Twist) : Act (SiteId L H) K where
  toFun := fullOp t
  map_add' u v := by
    have h : source t (u+v) = fun x => source t u x + source t v x := by
      funext x; simp only [source,removed,map_add]
    change mean _ (source t (u+v)) = mean (dom L H) (source t u) + mean (dom L H) (source t v)
    rw [h,mean,integral_add (source_int t u) (source_int t v),smul_add]
    rfl
  map_smul' a u := by
    have h : source t (a • u) = fun x => a • source t u x := by
      funext x; simp only [source,removed,map_smul]
    change mean (dom L H) (source t (a • u)) = a • mean (dom L H) (source t u)
    rw [h,mean,integral_smul,smul_comm]
    rfl

theorem interaction_apply : interaction L H K t v = fullOp t v := rfl

theorem full_inner :
    ⟪v,fullOp t w⟫_ℂ = (weight:ℂ) * ∫ x in dom L H, ⟪removed t v x,removed t w x⟫_ℂ := by
  change ⟪v,mean (dom L H) (source t w)⟫_ℂ = _
  rw [mean,inner_smul_right,← integral_inner (source_int t w) v]
  simp only [source,LinearMap.adjoint_inner_right,removed]

theorem full_ip :
    ip v (fullOp t w) = weight * ∫ x in dom L H, ip (removed t v x) (removed t w x) := by
  rw [ip,full_inner,Complex.re_ofReal_mul]
  congr 1
  exact (integral_re (((removed_cont t v).inner (𝕜:=ℂ) (removed_cont t w)).continuousOn.integrableOn_compact
    (compact_dom ..))).symm

theorem full_diag : ip v (fullOp t v) = contact t v := by
  simp only [full_ip,ip_self,contact]

theorem interaction_symm : (interaction L H K t).IsSymmetric := by
  intro a b
  rw [interaction_apply,interaction_apply,← inner_conj_symm,full_inner,full_inner,
    map_mul,Complex.conj_ofReal,← integral_conj]
  simp only [inner_conj_symm]

theorem Below.interaction (hv : Below (n+2) v) :
    Below (n+2) (Canonical.interaction L H K t v) := by
  change Below (n+2) (mean (dom L H) (source t v))
  apply (slab ..).smul_mem
  intro s hs
  change EuclideanSpace.proj s (∫ x in dom L H, source t v x) = 0
  rw [← ContinuousLinearMap.integral_comp_comm _ (source_int t v)]
  have he (x : ℂ) : EuclideanSpace.proj s (source t v x) = 0 := by
    have hb : Below (n+2) (source t v x) := by
      rw [source,removed,hitAt,pair_adj]
      exact (slab ..).smul_mem _ (((hv.pair _).adj _).adj _)
    exact hb s hs
  simp only [he,integral_zero]

end FCI.Bose.Canonical
