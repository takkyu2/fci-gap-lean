module

public import FCI.Bose.Cap.Reduction
public import FCI.HitRule

/-!
# Exact positive quadrature of the contact channel on a single tile
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Cap
open Box MeasureTheory Canonical Hol
variable {L H K n m : ℕ} {t s : Twist} {v w : Full L H K}

open Cooling
variable {i : SiteId L H}

def atTile (i : SiteId L H) (z : ℂ) := Bose.tile i + z

def hitC (K : ℕ) (t : Twist) (i : SiteId L H) (z : ℂ) : Obs (Full L H K) :=
  LinearMap.toContinuousLinearMap (hitAt L H K t (atTile i z))

def dataAt (K : ℕ) (t : Twist) (i : SiteId L H) (z : ℂ) : Channel (Full L H K) :=
  pull (hitC K t i z)

theorem dataAt_cont (K : ℕ) (t : Twist) (i : SiteId L H) : Continuous (dataAt K t i) := by
  refine pull_cont.comp (continuous_clm_apply.mpr fun v => ?_)
  exact (removed_cont t v).comp ((continuous_const (y := Bose.tile i)).add continuous_id)

structure Rule (K : ℕ) (t : Twist) (i : SiteId L H) where
  I : Type
  finite : Fintype I
  z : I → ℂ
  w : I → ℝ
  inside : ∀ j, z j ∈ Canonical.patch
  pos : ∀ j, 0 ≤ w j
  total : ∑ j, w j = π
  exactSum : (∑ j, w j • dataAt K t i (z j)) = ∫ z in Canonical.patch, dataAt K t i z

attribute [instance] Rule.finite

theorem patch_compact : IsCompact Canonical.patch := Box.compact_tile ..

theorem rule_exists (K : ℕ) (t : Twist) (i : SiteId L H) : Nonempty (Rule K t i) := by
  have hm : volume.real Canonical.patch = π := by rw [Canonical.patch,Frame.area]; simp
  have hn : volume Canonical.patch ≠ 0 := by
    intro h
    simp [Measure.real,h,pi_ne_zero.symm] at hm
  obtain ⟨I,hI,z,w,hz,hw,hs,he⟩ :=
    positive_rule (V := Channel (Full L H K)) (f := dataAt K t i) patch_compact hn (dataAt_cont K t i)
  exact ⟨I,hI,z,w,hz,hw,hs.trans hm,he⟩

def Rule.price (p : Rule K t i) (j : p.I) := weight*p.w j

theorem Rule.price_nn (p : Rule K t i) (j : p.I) : 0 ≤ p.price j :=
  mul_nonneg weight_pos.le (p.pos j)

theorem Rule.unit (p : Rule K t i) : ∑ j, p.price j = 1 := by
  rw [show (∑ j, p.price j) = weight * ∑ j, p.w j from (mul_sum ..).symm, p.total,weight]
  exact one_div_mul_cancel pi_ne_zero

end FCI.Bose.Cap
