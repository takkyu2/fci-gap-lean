module

public import FCI.Evolution

/-!
# Exponential envelopes for a perturbed contraction semigroup
-/

@[expose] public section
noncomputable section
open Real
namespace FCI.Cooling

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {f g : ℝ → X} {G : Obs X} {t b v : ℝ}

theorem Contractive.exponential (hg : Contractive G) (ht : 0 ≤ t)
    (hf : ∀ s, HasDerivAt f (g s) s) (hi : ‖f 0‖ ≤ b)
    (he : ∀ s ∈ Set.Ico 0 t, ‖g s - G (f s)‖ ≤ v*b*exp (v*s)) :
    ‖f t‖ ≤ b*exp (v*t) := by
  have hd (x) : HasDerivAt (fun s => b*exp (v*s)) (v*b*exp (v*x)) x := by
    have h := ((hasDerivAt_exp (v*x)).comp x ((hasDerivAt_id' x).const_mul v)).const_mul b
    rw [show v*b*exp (v*x) = b*(exp (v*x)*(v*1)) by ring]
    exact h
  exact hg.bound ht hf hd (by simpa using hi) he

omit [CompleteSpace X] in
theorem map_derivative (K : Obs X) {x : X} {s : ℝ} (h : HasDerivAt f x s) :
    HasDerivAt (fun r => K (f r)) (K x) s :=
  (K.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt _ h

theorem Contractive.test (hg : Contractive G) (ht : 0 ≤ t) (K L : Obs X)
    (x : X) (hi : ‖K x‖ ≤ b)
    (he : ∀ s ∈ Set.Ico 0 t,
      ‖K (L (evolve L s x)) - G (K (evolve L s x))‖ ≤ v*b*exp (v*s)) :
    ‖K (evolve L t x)‖ ≤ b*exp (v*t) := by
  refine hg.exponential ht (fun s => map_derivative K (evolve_time' L x s)) ?_ he
  simpa only [evolve_zero,one_apply_eq_self] using hi

theorem Contractive.deviation (hg : Contractive G) (ht : 0 ≤ t) (L : Obs X)
    (x : X) (hb : 0 ≤ b)
    (he : ∀ s ∈ Set.Ico 0 t, ‖(L-G) (evolve L s x)‖ ≤ v*b*exp (v*s)) :
    ‖evolve L t x - evolve G t x‖ ≤ b*exp (v*t) := by
  refine hg.exponential ht (fun s => (evolve_time' L x s).sub (evolve_time' G x s))
    (by simpa only [Pi.sub_apply,evolve_zero,sub_self,norm_zero] using hb) ?_
  intro s hs
  rw [Pi.sub_apply,map_sub,sub_sub_sub_cancel_right]
  exact he s hs

end FCI.Cooling
