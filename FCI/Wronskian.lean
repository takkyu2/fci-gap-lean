module

public import FCI.Jets
public import FCI.HalfZero
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Complex derivatives of physical annihilator products

The entire row is differentiated coefficient by coefficient. The scalar
order bound applies after any fixed bounded linear observation.
-/

@[expose] public section
noncomputable section

open Finset MeromorphicOn
namespace FCI.Jets
open Fock

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {v : ι → ℂ → ℂ}

def jets (v : ι → ℂ → ℂ) (z : ℂ) (j : ℕ) : Op ι :=
  mode fun i => iteratedDeriv j (v i) z

theorem anti (v : ι → ℂ → ℂ) (z : ℂ) : Anti (jets v z) :=
  fun _ _ => mode_mode _ _

theorem derivative_mode (hv : ∀ i, Differentiable ℂ (v i)) (j : ℕ) (z : ℂ) :
    HasDerivAt (fun w => LinearMap.toContinuousLinearMap (jets v w j))
      (LinearMap.toContinuousLinearMap (jets v z (j+1))) z := by
  simp only [jets, mode, map_sum, map_smul, iteratedDeriv_succ]
  apply HasDerivAt.fun_sum
  intro i _
  have h : Differentiable ℂ (iteratedDeriv j (v i)) :=
    ContDiff.differentiable_iteratedDeriv j ((hv i).contDiff (n := ⊤)) (by simp)
  exact (h z).hasDerivAt.smul_const (LinearMap.toContinuousLinearMap (ann i))

theorem applied (hv : ∀ i, Differentiable ℂ (v i)) (j : ℕ) {z : ℂ}
    {f : ℂ → State ι} {u : State ι} (hf : HasDerivAt f u z) :
    HasDerivAt (fun w => jets v w j (f w)) (jets v z (j+1) (f z) + jets v z j u) z := by
  exact (derivative_mode hv j z).clm_apply hf

theorem single (hv : ∀ i, Differentiable ℂ (v i)) (j : ℕ) (ψ : State ι) (z : ℂ) :
    HasDerivAt (fun w => jets v w j ψ) (jets v z (j+1) ψ) z := by
  simpa using! applied hv j (hasDerivAt_const (𝕜 := ℂ) z ψ)

theorem derivative₂ (hv : ∀ i, Differentiable ℂ (v i)) (ψ : State ι) (n i j : ℕ) (z : ℂ) :
    HasDerivAt (fun w => w₂ (jets v w) ψ n i j) (w₂ (jets v z) ψ (n+1) i j) z := by
  induction n generalizing i j with
  | zero => exact applied hv i (single hv j ψ z)
  | succ n ih =>
    rw [w₂]
    exact (ih (i+1) j).add (ih i (j+1))

theorem derivative₃ (hv : ∀ i, Differentiable ℂ (v i)) (ψ : State ι) (n i j k : ℕ) (z : ℂ) :
    HasDerivAt (fun w => w₃ (jets v w) ψ n i j k) (w₃ (jets v z) ψ (n+1) i j k) z := by
  induction n generalizing i j k with
  | zero =>
    have he := applied hv i (applied hv j (single hv k ψ z))
    rw [map_add, ← add_assoc] at he
    exact he
  | succ n ih =>
    rw [w₃]
    exact ((ih (i+1) j k).add (ih i (j+1) k)).add (ih i j (k+1))

def pair (v : ι → ℂ → ℂ) (ψ : State ι) (z : ℂ) := w₂ (jets v z) ψ 0 0 1
def triple (v : ι → ℂ → ℂ) (ψ : State ι) (z : ℂ) := w₃ (jets v z) ψ 0 0 1 2

theorem iter_pair (hv : ∀ i, Differentiable ℂ (v i)) (ψ : State ι) (n : ℕ) :
    iteratedDeriv n (pair v ψ) = fun z => w₂ (jets v z) ψ n 0 1 := by
  induction n with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun z => (derivative₂ hv ψ n 0 1 z).deriv

theorem iter_triple (hv : ∀ i, Differentiable ℂ (v i)) (ψ : State ι) (n : ℕ) :
    iteratedDeriv n (triple v ψ) = fun z => w₃ (jets v z) ψ n 0 1 2 := by
  induction n with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun z => (derivative₃ hv ψ n 0 1 2 z).deriv

theorem pair_diff (hv : ∀ i, Differentiable ℂ (v i)) (ψ : State ι) :
    Differentiable ℂ (pair v ψ) := fun z => (derivative₂ hv ψ 0 0 1 z).differentiableAt

theorem triple_diff (hv : ∀ i, Differentiable ℂ (v i)) (ψ : State ι) :
    Differentiable ℂ (triple v ψ) := fun z => (derivative₃ hv ψ 0 0 1 2 z).differentiableAt

theorem observation_order {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ → E} (hf : Differentiable ℂ f) (l : E →L[ℂ] ℂ)
    {z c : ℂ} {U : Set ℂ} {k : ℕ} (hz : z ∈ U) (hc : l (f c) ≠ 0)
    (hk : ∀ i < k, l (iteratedDeriv i f z) = 0) :
    (k:ℝ) ≤ (divisor (fun w => l (f w)) U z : ℝ) := by
  let g := fun w => l (f w)
  have hg : Differentiable ℂ g := l.differentiable.comp hf
  have hd : ∀ i, iteratedDeriv i g = fun w => l (iteratedDeriv i f w) := by
    intro i
    induction i with
    | zero => simp [g]
    | succ i ih =>
      rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
      have hf' : Differentiable ℂ (iteratedDeriv i f) :=
        ContDiff.differentiable_iteratedDeriv i (hf.contDiff (n := ⊤)) (by simp)
      exact funext fun w => (l.hasFDerivAt.comp_hasDerivAt w (hf' w).hasDerivAt).deriv
  have ho : (k : ℕ∞) ≤ analyticOrderAt g z := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hg.analyticAt z)]
    intro i hi
    rw [hd]
    exact hk i hi
  have ha : AnalyticOnNhd ℂ g U := fun w _ => hg.analyticAt w
  obtain ⟨n,hn⟩ := ENat.ne_top_iff_exists.mp
    (FCI.Frame.entire_order hg (c := c) hc (z := z))
  change (k:ℝ) ≤ (divisor g U z : ℝ)
  rw [ha.divisor_apply hz, ← hn, ENat.map_natCast, WithTop.untop₀_coe]
  rw [← hn] at ho
  exact_mod_cast ho

end FCI.Jets
