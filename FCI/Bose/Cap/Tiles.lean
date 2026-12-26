module

public import FCI.Bose.Cap.Grid

/-!
# Exact evaluation of tile-restricted post-detection energies
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Cap
open Box MeasureTheory Canonical Hol
variable {L H K n m : ℕ} {t s : Twist} {v w : Full L H K}
open Cooling
variable {i j : SiteId L H}

theorem Rule.quadratic (p : Rule K t i) (A : Act (SiteId L H) K) (v : Full L H K) :
    (∑ u, ip (Cap.detect K (p.word u) v) (A (Cap.detect K (p.word u) v))) =
      weight * ∫ x in Canonical.patch, ip (removed t v (atTile i x))
        (A (removed t v (atTile i x))) := by
  refine Eq.trans ?_ (p.real (LinearMap.toContinuousLinearMap A) v v)
  refine sum_congr rfl fun u _ => ?_
  rw [p.detect,map_smul,ip,inner_smul_left,inner_smul_right,←mul_assoc,
    Complex.conj_mul',← Complex.ofReal_pow,p.amp_sq,Complex.re_ofReal_mul]
  rfl

def Rule.block (p : Rule K t i) : Act (SiteId L H) K :=
  ∑ u, (LinearMap.adjoint (Cap.detect K (p.word u))).comp (Cap.detect K (p.word u))

theorem Rule.block_ip (p : Rule K t i) (v : Full L H K) :
    ip v (p.block v) = portion t v i := by
  rw [block,LinearMap.sum_apply,ip_sum',← p.row]
  refine sum_congr rfl fun u _ => ?_
  rw [LinearMap.comp_apply,ip,LinearMap.adjoint_inner_right]
  exact ip_self _

def selected (f : SiteId L H → Bool) (t : Twist) (v : Full L H K) :=
  ∑ i, if f i then 0 else portion t v i

def Grid.keep (G : Grid L H K t) (f : SiteId L H → Bool) : Act (SiteId L H) K :=
  ∑ i, if f i then 0 else (G.rule i).block

theorem Grid.keep_ip (G : Grid L H K t) (f : SiteId L H → Bool) (v : Full L H K) :
    ip v (G.keep f v) = selected f t v := by
  rw [keep,LinearMap.sum_apply,ip_sum',selected]
  refine sum_congr rfl fun i _ => ?_
  split
  · simp [ip]
  exact (G.rule i).block_ip v

theorem Rule.keep_eq (p : Rule K t i) (G : Grid L H K t) (f : SiteId L H → Bool)
    (v : Full L H K) :
    (∑ u, selected f t (Cap.detect K (p.word u) v)) =
      weight * ∫ x in Canonical.patch, selected f t (removed t v (atTile i x)) := by
  simpa only [G.keep_ip] using p.quadratic (G.keep f) v

end FCI.Bose.Cap
