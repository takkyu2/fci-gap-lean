module

public import FCI.Minimum

/-!
# An extensive comparison by testing the minimum of a modified form

Large constants in the density estimate never multiply a replacement
error. Only the previous comparison coefficient enters the choice of the
radius. No simultaneous changes at different centres are needed.
-/

@[expose] public section
noncomputable section
namespace FCI.Refill
open Fock

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {X E Y D H : State ι → ℝ} {G : Drive ι} {d B ε : ℝ}

/-- H is the actual charge score with d times the detection rate D set aside. -/
structure Test (G : Drive ι) (X E Y D H : State ι → ℝ) (d B ε : ℝ) : Prop where
  rule : MinimumRule G
  charge : ∀ v, G X v ≤ -H v - d * D v
  energy : ∀ v, G E v ≤ ε * E v
  error : ∀ v, G Y v ≤ ε * E v
  score : ∀ v, -(B * D v) ≤ G H v

theorem Test.tilt (ht : Test G X E Y D H d B ε)
    (hx : Regular X) (he : Regular E) (hy : Regular Y) (hh : Regular H)
    (hd : 0 ≤ D) (hen : 0 ≤ E) {C k a η : ℝ} (hc : 0 ≤ C) (hk : k ≤ 0)
    (ha : 0 < a) (hη : 0 < η) (hb : a*B ≤ d)
    (hε : a*((C+(η-k))*ε) ≤ η)
    (old : ∀ v, k*E v ≤ X v + C*Y v) :
    ∀ v, a*H v ≤ X v + C*Y v + (η-k)*E v := by
  let F := X + C • Y + (η-k) • E - a • H
  have hf : Regular F :=
    ((hx.add (hy.smul C)).add (he.smul (η-k))).sub (hh.smul a)
  have hpos : 0 ≤ F := by
    apply ht.rule.nonnegative hf
    intro v hv
    have h₁ := ht.charge v
    have h₂ := mul_le_mul_of_nonneg_left (ht.error v) hc
    have h₃ := mul_le_mul_of_nonneg_left (ht.energy v) (by linarith : 0 ≤ η-k)
    have h₄ := mul_le_mul_of_nonneg_left (ht.score v) ha.le
    have hb' := mul_le_mul_of_nonneg_right hb (hd v)
    have hle : G F v ≤ -H v + ((C+(η-k))*ε)*E v := by
      simp only [F,map_add,map_sub,map_smul,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      linarith only [h₁,h₂,h₃,h₄,hb']
    change X v + C*Y v + (η-k)*E v - a*H v < 0 at hv
    refine hle.trans_lt ?_
    apply lt_of_mul_lt_mul_left _ ha.le
    linarith only [hv,old v,mul_le_mul_of_nonneg_right hε (hen v)]
  intro v
  exact sub_nonneg.mp (hpos v)

theorem Test.improve (ht : Test G X E Y D H d B ε)
    (hx : Regular X) (he : Regular E) (hy : Regular Y) (hh : Regular H)
    (hd : 0 ≤ D) (hen : 0 ≤ E) {C k a η K : ℝ} (hc : 0 ≤ C) (hk : k ≤ 0)
    (ha : 0 < a) (hη : 0 < η) (hb : a*B ≤ d)
    (hε : a*((C+(η-k))*ε) ≤ η)
    (old : ∀ v, k*E v ≤ X v + C*Y v)
    (gain : ∀ v, d * D v ≤ H v + K * Y v) :
    ∀ v, k*E v + a*d*D v ≤ X v + (C+a*K)*Y v + η*E v := by
  have h := ht.tilt hx he hy hh hd hen hc hk ha hη hb hε old
  intro v
  linarith only [h v,mul_le_mul_of_nonneg_left (gain v) ha.le]

end FCI.Refill
