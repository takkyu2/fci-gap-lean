module

public import FCI.Bose.Relax.Supported
public import FCI.DisjointTerms

/-!
# Commutation for disjoint homogeneous dissipators on capped sites
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Relax
open Cooling
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {S T : Finset ι} {d e : ℤ} {A B C D X : Bounded ι}

theorem sandwich_switch {z : ℂ} (h : A*C = z • (C*A)) (k : B*D = z • (D*B)) :
    Commute (sandwich A B) (sandwich C D) := by
  apply ContinuousLinearMap.ext
  intro Y
  simp only [mul_apply_eq_comp,sandwich_apply]
  calc
    _ = A*C*Y*(D*B) := by simp only [mul_assoc]
    _ = C*A*Y*(B*D) := by rw [h,k,smul_mul_assoc,smul_mul_assoc,mul_smul_comm]
    _ = _ := by simp only [mul_assoc]

theorem sandwich_commute (ha : Supported S (-d) A) (hb : Supported S d B)
    (hc : Supported T (-e) C) (hd : Supported T e D) (hst : Disjoint S T) :
    Commute (sandwich A B) (sandwich C D) := by
  apply sandwich_switch (z:=1)
  · rw [one_smul]; exact (ha.commute hc hst).eq
  rw [one_smul]; exact (hb.commute hd hst).eq

theorem Supported.rate (ha : Supported S d A) (hb : Supported S d B) :
    Supported S 0 (star A*B) := by
  simpa only [neg_add_cancel] using ha.adj.mul hb

theorem super_smul {F G : Channel (Room ι)} (h : Commute F G) (z : ℂ) :
    Commute F (z • G) := by
  apply ContinuousLinearMap.ext
  intro Y
  rw [mul_apply_eq_comp,mul_apply_eq_comp,smul_apply,smul_apply,map_smul,← mul_apply_eq_comp,
    h.eq,mul_apply_eq_comp]

theorem sandwich_dissipator (ha : Supported S (-d) A) (hb : Supported S d B)
    (hc : Supported T e C) (hd : Supported T e D) (hst : Disjoint S T) :
    Commute (sandwich A B) (dissipator C D) := by
  have hi : Supported T (-0) 1 := by rw [neg_zero]; exact .one _
  have hr : Supported T (-0) (star C * D) := by rw [neg_zero]; exact hc.rate hd
  exact (sandwich_commute ha hb hc.adj hd hst).sub_right
    (super_smul ((sandwich_commute ha hb hr (.one _) hst).add_right
      (sandwich_commute ha hb hi (hc.rate hd) hst)) _)

theorem dissipator_commute (ha : Supported S d A) (hb : Supported S d B)
    (hc : Supported T e C) (hd : Supported T e D) (hst : Disjoint S T) :
    Commute (dissipator A B) (dissipator C D) := by
  have hi : Supported S (-0) 1 := by rw [neg_zero]; exact .one _
  have hr : Supported S (-0) (star A * B) := by rw [neg_zero]; exact ha.rate hb
  exact (sandwich_dissipator ha.adj hb hc hd hst).sub_left
    (super_smul ((sandwich_dissipator hr (.one _) hc hd hst).add_left
      (sandwich_dissipator hi (ha.rate hb) hc hd hst)).symm _).symm

theorem Supported.dissipate (ha : Supported S d A) (hb : Supported S d B)
    (hx : Supported S e X) : Supported S e (dissipator A B X) := by
  rw [dissipator_apply]
  apply Supported.sub
  · simpa only [show -d+e+d = e from by omega] using (ha.adj.mul hx).mul hb
  · apply Supported.smul
    apply Supported.add
    · simpa only [zero_add] using (ha.rate hb).mul hx
    · simpa only [add_zero] using hx.mul (ha.rate hb)

theorem Supported.evolve {G : Channel (Room ι)}
    (h : ∀ B, Supported S d B → Supported S d (G B)) (t : ℝ)
    {X : Bounded ι} (hx : Supported S d X) : Supported S d (Cooling.evolve G t X) :=
  evolve_invariant (W := Supported.space S d) (Supported.closed _ _) h t hx
end FCI.Bose.Relax
