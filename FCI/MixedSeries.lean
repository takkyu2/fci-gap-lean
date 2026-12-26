module

public import FCI.KernelTerm

/-!
# Mixed Taylor coefficients of a coherent Gram matrix
-/

@[expose] public section
noncomputable section
open Real Finset
open scoped ComplexConjugate
namespace FCI.JetSeries

variable {ι J : Type*} [Fintype ι] {f g : ι → ℂ → ℂ} {c r : J → ℂ}

def mixed (f g : ι → ℂ → ℂ) (u s : ℂ) :=
  ∑ i, reflect (g i) u * f i s

theorem mixed_first (hf : ∀ i, Differentiable ℂ (f i)) (g : ι → ℂ → ℂ) (u : ℂ) (n : ℕ) :
    iteratedDeriv n (mixed f g u) 0 = ∑ i, iteratedDeriv n (f i) 0 * reflect (g i) u := by
  have h (i) (_ : i ∈ univ) := ((hf i).const_mul (reflect (g i) u)).contDiff
    (n := n) |>.contDiffAt (x := 0)
  unfold mixed
  rw [iteratedDeriv_fun_sum h]
  refine sum_congr rfl fun i _ => ?_
  rw [iteratedDeriv_const_mul _ (hf i).contDiff.contDiffAt,mul_comm]

theorem mixed_second (hg : ∀ i, Differentiable ℂ (g i)) (a : ι → ℂ) (k : ℕ) :
    iteratedDeriv k (fun u => ∑ i, a i * reflect (g i) u) 0 =
      ∑ i, a i * conj (iteratedDeriv k (g i) 0) := by
  have h (i) (_ : i ∈ univ) := ((reflect_diff (hg i)).const_mul (a i)).contDiff
    (n := k) |>.contDiffAt (x := 0)
  rw [iteratedDeriv_fun_sum h]
  refine sum_congr rfl fun i _ => ?_
  rw [iteratedDeriv_const_mul _ (reflect_diff (hg i)).contDiff.contDiffAt,reflect_iter]
  simp [reflect]

theorem mixed_images (hf : ∀ i, Differentiable ℂ (f i)) (hg : ∀ i, Differentiable ℂ (g i))
    (hc : ∀ j, ‖c j‖ = exp (-‖r j‖^2/2)) (hr : Summable fun j => exp (-‖r j‖^2/4))
    (h : ∀ u s, HasSum (fun j => kernelTerm (c j) (r j) u s) (mixed f g u s)) (n k : ℕ) :
    HasSum (fun j => c j * imageCoeff (r j) n k)
      (∑ i, iteratedDeriv n (f i) 0 * conj (iteratedDeriv k (g i) 0)) := by
  have ht (u) : Normal (fun j => kernelTerm (c j) (r j) u) := fun R _ =>
    ⟨_,hr.mul_left (price ‖u‖ R),fun j _ hs => bound_term (hc j) hs⟩
  have hs (u : ℂ) : HasSum (fun j => c j * coefficient (r j) n u)
      (∑ i, iteratedDeriv n (f i) 0 * reflect (g i) u) := by
    rw [← mixed_first hf]
    exact (deriv_series (ht u) (fun j => term_diff _ _ _) (h u) n 0).congr_fun
      (fun j => (term_iter ..).symm)
  have hu : Normal (fun j u => c j * coefficient (r j) n u) := fun R _ =>
    ⟨_,hr.mul_left (price R n),fun j _ hz => bound_coeff (hc j) hz n⟩
  rw [← mixed_second hg (fun i => iteratedDeriv n (f i) 0)]
  apply (deriv_series hu (fun j => (coeff_diff (r j) n).const_mul _) hs k 0).congr_fun
  intro j
  rw [iteratedDeriv_const_mul _ (coeff_diff (r j) n).contDiff.contDiffAt]
  rfl

end FCI.JetSeries
