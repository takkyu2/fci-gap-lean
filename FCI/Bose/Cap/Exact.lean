module

public import FCI.Bose.Cap.Rule

/-!
# Weights normalized to one and exact evaluation after any intervening observable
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

def Rule.point (p : Rule K t i) (j : p.I) := atTile i (p.z j)

set_option maxHeartbeats 850000 in
theorem Rule.inner (p : Rule K t i) (B : Obs (Full L H K)) (v w : Full L H K) :
    (∑ j, (p.w j:ℂ) * ⟪removed t v (p.point j),B (removed t w (p.point j))⟫_ℂ) =
      ∫ z in Canonical.patch, ⟪removed t v (atTile i z),B (removed t w (atTile i z))⟫_ℂ := by
  let A : Channel (Full L H K) →ₗ[ℂ] ℂ :=
    { toFun := fun D => ⟪v,D B w⟫_ℂ
      map_add' := by intro a b; simp [inner_add_right]
      map_smul' := by intro c a; simp [inner_smul_right] }
  have he := eval_rule (V := Channel (Full L H K)) (f := dataAt K t i)
    (p := p.z) (w := p.w) patch_compact (dataAt_cont K t i) p.exactSum A
  have ha (z : ℂ) : A (dataAt K t i z) =
      ⟪removed t v (atTile i z),B (removed t w (atTile i z))⟫_ℂ := by
    change ⟪v,dataAt K t i z B w⟫_ℂ = _
    rw [dataAt,pull_inner]
    rfl
  simpa only [ha,point] using he

theorem cont_atTile (i : SiteId L H) : Continuous (atTile i) :=
  (continuous_const (y:=Bose.tile i)).add continuous_id

theorem Rule.real (p : Rule K t i) (B : Obs (Full L H K)) (v w : Full L H K) :
    (∑ j, p.price j * ip (removed t v (p.point j)) (B (removed t w (p.point j)))) =
      weight * ∫ z in Canonical.patch, ip (removed t v (atTile i z)) (B (removed t w (atTile i z))) := by
  have he := congrArg Complex.re (p.inner B v w)
  rw [Complex.re_sum] at he
  simp only [Complex.re_ofReal_mul] at he
  simp only [price,mul_assoc,←mul_sum,ip,he]
  congr 1
  exact (integral_re ((((removed_cont t v).comp (cont_atTile i)).inner (𝕜:=ℂ)
    (B.continuous.comp ((removed_cont t w).comp (cont_atTile i)))).continuousOn.integrableOn_compact patch_compact)).symm

def portion (t : Twist) (v : Full L H K) (i : SiteId L H) :=
  weight * ∫ z in Canonical.patch, mass t v (atTile i z)

theorem Rule.portion_eq (p : Rule K t i) (v : Full L H K) :
    (∑ j, p.price j * mass t v (p.point j)) = portion t v i := by
  simpa only [one_apply_eq_self,ip_self,Canonical.mass,portion] using p.real 1 v v

end FCI.Bose.Cap
