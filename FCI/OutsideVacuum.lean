module

public import FCI.AuxCeiling

/-!
# Testing a local observable after emptying its complement

Only the test observable needs compact support. The charge cost of the
new state is bounded by the number of physical orbitals in that support.
-/

@[expose] public section
noncomputable section
open Finset
open scoped InnerProductSpace
namespace FCI.Fock
open Cooling

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {d : ι → ℝ} {S : Finset ι} {A : BOp ι}

theorem Valves.inner_re (a : Valves S d) (v w : State ι) :
    ∑ j, (⟪a.op j v,a.op j w⟫_ℂ).re = (⟪v,w⟫_ℂ).re := by
  have he := a.loss.norm (v+w)
  simp only [map_add,norm_add_sq (𝕜 := ℂ),sum_add_distrib,← mul_sum,a.loss.norm] at he
  change ∑ j, RCLike.re ⟪a.op j v,a.op j w⟫_ℂ = RCLike.re ⟪v,w⟫_ℂ
  linarith

theorem Valves.untouched (a : Valves Sᶜ d) (ha : Supported S 0 A) (v : State ι) :
    ∑ j, Cooling.val A (a.op j v) = Cooling.val A v := by
  refine Eq.trans ?_ (a.inner_re v (A v))
  refine sum_congr rfl fun i _ => ?_
  have he := Body.commute ha (a.body i) disjoint_compl_right
  have hf : A (a.op i v) = a.op i (A v) := LinearMap.congr_fun he.eq v
  rw [Cooling.val,hf]

theorem Valves.outside (a : Valves Sᶜ (fun _ => 0)) (v : State ι) :
    ∑ j, countIn univ (a.op j v) ≤ S.card * ‖v‖^2 := by
  rw [a.loss.count,← nsmul_eq_mul,← sum_const]
  have ht : ∀ i, valve Sᶜ (fun _ => 0) i ^ 2 * ‖ann i v‖^2 =
      if i ∈ S then ‖ann i v‖^2 else 0 := by
    intro i
    by_cases hi : i ∈ S <;> simp [valve,hi]
  simp only [ht,← sum_filter,filter_mem_eq_inter,univ_inter]
  refine sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (ann_contract i v) 2

theorem Supported.occupation_bound (h : Supported S 0 A) {c b : ℝ} (hb : 0 ≤ b)
    (he : ∀ v, |Cooling.val A v| ≤ c*‖v‖^2 + b*countIn univ v) :
    BoundedBy A (c + b*S.card) := by
  obtain ⟨a⟩ := valves (fun _ => 0) (fun _ => ⟨le_rfl,zero_le_one⟩) Sᶜ
  intro v
  rw [← a.untouched h]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => he (a.op i v)).trans ?_)
  rw [sum_add_distrib,← mul_sum,← mul_sum,a.loss.norm,add_mul,mul_assoc b]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (a.outside v) hb)

end FCI.Fock
