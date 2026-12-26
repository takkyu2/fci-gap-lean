module

public import FCI.Bose.Pour.Form
public import FCI.Bose.Pour.Swap

/-!
# A quadratic minimum principle for charge recovery by a patch and its first variation
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Pour
open Fock
variable {ι : Type} [Fintype ι] [DecidableEq ι]
open Hol
variable {f g : State ι → ℝ} {u v : State ι}

def FormRule (G : Drive ι) :=
  ∀ (f : State ι → ℝ), Form f → ∀ (w : State ι), ‖w‖ = 1 →
    (∀ u, f w * ‖u‖^2 ≤ f u) → 0 ≤ G f w

theorem FormRule.sum {I : Type} {A : I → Drive ι} (s : Finset I)
    (h : ∀ i ∈ s, FormRule (A i)) : FormRule (∑ i ∈ s, A i) := by
  intro f hf w hw hm
  rw [LinearMap.sum_apply,Finset.sum_apply]
  exact sum_nonneg fun i hi => h i hi f hf w hw hm

theorem FormRule.smul {A : Drive ι} (h : FormRule A) {c : ℝ} (hc : 0 ≤ c) :
    FormRule (c • A) := fun f hf w hw hm => mul_nonneg hc (h f hf w hw hm)

theorem FormRule.nonnegative {A : Drive ι} (h : FormRule A) (hf : Form f)
    (hn : ∀ v, f v < 0 → A f v < 0) : 0 ≤ f := by
  intro v
  by_contra! he
  obtain ⟨w,hw,hk,ht⟩ := hf.1.minimum he
  exact not_lt.mpr (h f hf w hw ht) (hn w hk)

def shot (W : Op ι) (B : Finset ι) (a : State ι) : Drive ι where
  toFun f v := (∑ s, f (crossPatch B s (W v) a)) - slope f v (LinearMap.adjoint W (W v))
  map_add' f g := funext fun v => by simp only [Pi.add_apply,slope_add,sum_add_distrib]; ring
  map_smul' c f := funext fun v => by
    simp only [Pi.smul_apply,smul_eq_mul,slope_smul,← mul_sum,RingHom.id_apply,mul_sub]

theorem shot_apply (W : Op ι) (B : Finset ι) (a : State ι) (f : State ι → ℝ) (v : State ι) :
    shot W B a f v = (∑ s, f (crossPatch B s (W v) a)) -
      slope f v (LinearMap.adjoint W (W v)) := rfl

theorem shot_rule (W : Op ι) (B : Finset ι) {a : State ι} (ha : ‖a‖ = 1) :
    FormRule (shot W B a) := by
  intro f hf v hv hm
  have h := sum_le_sum (s := univ) fun s _ => hm (crossPatch B s (W v) a)
  have he : ip v (LinearMap.adjoint W (W v)) = ‖W v‖^2 := by
    rw [ip,LinearMap.adjoint_inner_right,← ip_self]
    rfl
  rw [← mul_sum,crossPatch_norm,ha,one_pow,mul_one] at h
  rw [shot_apply,hf.at_minimum hv hm,he]
  exact sub_nonneg.mpr h

variable {X E Y D H : State ι → ℝ} {G : Drive ι} {d B ε : ℝ}

/-- H is the actual charge score with d times the detection rate D set aside. -/
structure Trial (G : Drive ι) (X E Y D H : State ι → ℝ) (d B ε : ℝ) : Prop where
  rule : FormRule G
  charge : ∀ v, G X v ≤ -H v - d * D v
  energy : ∀ v, G E v ≤ ε * E v
  error : ∀ v, G Y v ≤ ε * E v
  score : ∀ v, -(B * D v) ≤ G H v

theorem Trial.tilt (ht : Trial G X E Y D H d B ε)
    (hx : Form X) (he : Form E) (hy : Form Y) (hh : Form H)
    (hd : 0 ≤ D) (hen : 0 ≤ E) {C k a η : ℝ} (hc : 0 ≤ C) (hk : k ≤ 0)
    (ha : 0 < a) (hη : 0 < η) (hb : a*B ≤ d)
    (hε : a*((C+(η-k))*ε) ≤ η)
    (old : ∀ v, k*E v ≤ X v + C*Y v) :
    ∀ v, a*H v ≤ X v + C*Y v + (η-k)*E v := by
  let F := X + C • Y + (η-k) • E - a • H
  have hf : Form F :=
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

theorem Trial.improve (ht : Trial G X E Y D H d B ε)
    (hx : Form X) (he : Form E) (hy : Form Y) (hh : Form H)
    (hd : 0 ≤ D) (hen : 0 ≤ E) {C k a η K : ℝ} (hc : 0 ≤ C) (hk : k ≤ 0)
    (ha : 0 < a) (hη : 0 < η) (hb : a*B ≤ d)
    (hε : a*((C+(η-k))*ε) ≤ η)
    (old : ∀ v, k*E v ≤ X v + C*Y v)
    (gain : ∀ v, d * D v ≤ H v + K * Y v) :
    ∀ v, k*E v + a*d*D v ≤ X v + (C+a*K)*Y v + η*E v := by
  have h := ht.tilt hx he hy hh hd hen hc hk ha hη hb hε old
  intro v
  linarith only [h v,mul_le_mul_of_nonneg_left (gain v) ha.le]

end FCI.Bose.Pour
