module

public import FCI.Bose.Relax.ModeTerms

/-!
# Local testing after resetting all exterior sites to vacuum
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Relax
open Canonical Cap Loss Box Cooling
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {S T : Finset ι} {v : Room ι} {A : Bounded ι}

def EmptyOff (S : Finset ι) (v : Room ι) : Prop :=
  ∀ i ∉ S, down capacity i v = 0 ∧ mark capacity i (gate design.a) v = 0

variable {f : ι → ℝ}

theorem bank_inner (a : Bank capacity T f) (v w : Room ι) :
    ∑ j, (⟪a.op j v,a.op j w⟫_ℂ).re = (⟪v,w⟫_ℂ).re := by
  have he := a.law (v+w)
  simp only [map_add,norm_add_sq (𝕜 := ℂ),sum_add_distrib,← mul_sum,a.law] at he
  change ∑ j, RCLike.re ⟪a.op j v,a.op j w⟫_ℂ = RCLike.re ⟪v,w⟫_ℂ
  linarith

theorem untouched (a : Bank capacity Sᶜ f) (ha : Supported S 0 A) (v : Room ι) :
    ∑ j, val A (a.op j v) = val A v := by
  refine Eq.trans ?_ (bank_inner a v (A v))
  refine sum_congr rfl fun i _ => ?_
  have he : A (a.op i v) = a.op i (A v) := Body.disjoint ha (a.body i) disjoint_compl_right v
  rw [Cooling.val,he]

theorem outside (a : Bank capacity Sᶜ (fun _ => 0)) (i : a.I) (v : Room ι) :
    EmptyOff S (a.op i v) := by
  intro j hj
  exact ⟨by rw [a.pass,Loss.scale,ite_eq_left (mem_compl.mpr hj),Complex.ofReal_zero,zero_smul],
    a.reset i j (mem_compl.mpr hj) rfl _ v⟩

theorem Supported.test (h : Supported S 0 A) {b : ℝ}
    (he : ∀ v, EmptyOff S v → |val A v| ≤ b*‖v‖^2) : BoundedBy A b := by
  obtain ⟨a⟩ := bank_exists capacity (f:=fun _ : ι => 0) (fun _ => ⟨le_rfl,zero_le_one⟩) Sᶜ
  intro v
  rw [← untouched a h]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => he _ (outside a i v)).trans_eq ?_)
  rw [← mul_sum,a.law]

end FCI.Bose.Relax
