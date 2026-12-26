module

public import FCI.Minmax

/-!
# Spectral triplets in the Mathlib ordering and a finite perturbation lemma
-/

@[expose] public section
noncomputable section
open Module
open scoped InnerProductSpace
namespace FCI.Level

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {A B : Module.End ℂ E} {ε δ : ℝ}

omit [FiniteDimensional ℂ E] in
theorem form_add (A B : Module.End ℂ E) (v : E) :
    form (A+B) v = form A v + form B v := by
  rw [form,LinearMap.add_apply,inner_add_right,Complex.add_re]
  rfl

omit [FiniteDimensional ℂ E] in
theorem small_zero : Small (0 : Module.End ℂ E) 0 := fun v => by simp [form]

theorem cluster_of_bounds (ha : A.IsSymmetric) (hd : 3 < finrank ℂ E)
    {W : Submodule ℂ E} (hr : finrank ℂ W = 3)
    (hp : ∀ v, -ε * ‖v‖^2 ≤ form A v)
    (hg : ∀ v ∈ W, form A v ≤ ε * ‖v‖^2)
    (ho : ∀ v ∈ Wᗮ, (δ+ε)*‖v‖^2 ≤ form A v) : Cluster A ε δ := by
  let e := fun i : Fin (finrank ℂ E) => ha.eigenvalues rfl i.rev
  have hm : Monotone e := fun _ _ h => ha.eigenvalues_antitone rfl (Fin.rev_le_rev.mpr h)
  have h₃ : e ⟨2,by omega⟩ ≤ ε :=
    upper ha rfl _ (W := W) (by simp [hr]) hg
  have h₄ : δ+ε ≤ e ⟨3,hd⟩ :=
    lower ha rfl _ (W := W) (by simp [hr]) ho
  refine ⟨ha,hd,?_,hm ?_,hm ?_,h₃,?_⟩
  · apply lower ha rfl _ (W := ⊥) (by simp)
    exact fun v _ => hp v
  · exact show (0:ℕ) ≤ 1 by decide
  · exact show (1:ℕ) ≤ 2 by decide
  · exact le_sub_iff_add_le.mpr ((add_le_add le_rfl h₃).trans h₄)

theorem perturbed (ha : A.IsSymmetric) (hd : 3 < finrank ℂ E)
    {W : Submodule ℂ E} (hr : finrank ℂ W = 3)
    (hp : ∀ v, 0 ≤ form A v) (hg : ∀ v ∈ W, A v = 0)
    (ho : ∀ v ∈ Wᗮ, δ*‖v‖^2 ≤ form A v)
    (hb : B.IsSymmetric) (hs : Small B ε) : Cluster (A+B) ε (δ-2*ε) := by
  apply cluster_of_bounds (ha.add hb) hd hr
  · intro v
    rw [form_add,neg_mul]
    exact (abs_le.mp (hs v)).1.trans (le_add_of_nonneg_left (hp v))
  · intro v hv
    rw [form_add,form,hg v hv,inner_zero_right,Complex.zero_re,zero_add]
    exact (abs_le.mp (hs v)).2
  · intro v hv
    rw [form_add]
    linarith [ho v hv,(abs_le.mp (hs v)).1]

theorem unperturbed (ha : A.IsSymmetric) (hd : 3 < finrank ℂ E)
    {W : Submodule ℂ E} (hr : finrank ℂ W = 3)
    (hp : ∀ v, 0 ≤ form A v) (hg : ∀ v ∈ W, A v = 0)
    (ho : ∀ v ∈ Wᗮ, δ*‖v‖^2 ≤ form A v) : Cluster A 0 δ := by
  have h0 : (0 : Module.End ℂ E).IsSymmetric := by intro x y; simp
  simpa using perturbed ha hd hr hp hg ho h0 small_zero

end FCI.Level
