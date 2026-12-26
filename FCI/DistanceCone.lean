module

public import FCI.DistanceContact

/-!
# Propagation of many distances by one space-time comparison
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset Filter Topology Metric Real
namespace FCI.Radius
open Cooling

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
  {I : Type*} [Fintype I] {S : I → Submodule ℂ X} {w : I → ℝ}
  {f g : ℝ → X} {t C M : ℝ}

/-- At a single time, a contractive generator preserving the test space
can be removed. It need not depend continuously on time. -/
def Comparison (S : I → Submodule ℂ X) (w : I → ℝ) (C : ℝ) (x v : X) :=
  ∀ (D : ℝ), 0 ≤ D → (∀ j, error (S j) x ≤ D*w j) →
    ∀ i, ∃ G : Obs X, (∀ y ∈ S i, G y ∈ S i) ∧ Contractive G ∧ ‖v - G x‖ ≤ C*D*w i

theorem maximum {p : I → ℝ → ℝ} (hc : ∀ i, Continuous (p i)) (ht : 0 ≤ t) (j : I) :
    ∃ i s, s ∈ Set.Icc 0 t ∧ ∀ k r, r ∈ Set.Icc 0 t → p k r ≤ p i s := by
  choose a ha hb using fun i =>
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr ht) (hc i).continuousOn
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => p i (a i)) ⟨j,mem_univ _⟩
  exact ⟨i,a i,ha i,fun k r hr => (hb k hr).trans (hi k (mem_univ _))⟩

theorem cone (ht : 0 ≤ t) (hm : 0 ≤ M) (hw : ∀ i, 0 < w i)
    (hd : ∀ s, HasDerivAt f (g s) s)
    (h0 : ∀ i, error (S i) (f 0) ≤ M*w i)
    (he : ∀ s ∈ Set.Icc 0 t, Comparison S w C (f s) (g s)) (j : I) :
    error (S j) (f t) ≤ M * exp ((C+1)*t) * w j := by
  let p := fun i r => error (S i) (f r) / (exp ((C+1)*r)*w i)
  have hc (i : I) : Continuous (p i) := by
    have hf : Continuous f := continuous_iff_continuousAt.mpr fun r => (hd r).continuousAt
    exact ((continuous_infDist_pt (S i : Set X)).comp hf).div
      (by fun_prop) (fun r => (mul_pos (exp_pos _) (hw i)).ne')
  obtain ⟨i,s,hs,hmax⟩ := maximum hc ht j
  suffices h : p i s ≤ M by
    rw [mul_assoc]
    exact (div_le_iff₀ (mul_pos (exp_pos _) (hw j))).mp
      ((hmax j t (Set.right_mem_Icc.mpr ht)).trans h)
  by_contra! hn
  let B := p i s
  have hb : 0 < B := hm.trans_lt hn
  have bound (k : I) (r : ℝ) (hr : r ∈ Set.Icc 0 t) :
      error (S k) (f r) ≤ B * exp ((C+1)*r) * w k := by
    rw [mul_assoc]
    exact (div_le_iff₀ (mul_pos (exp_pos _) (hw k))).mp (hmax k r hr)
  have eq : error (S i) (f s) = B*exp ((C+1)*s)*w i := by
    rw [mul_assoc]
    exact (div_mul_cancel₀ _ (mul_pos (exp_pos _) (hw i)).ne').symm
  have hp : 0 < s := by
    refine lt_of_le_of_ne hs.1 fun hs' => ?_
    have hl := h0 i
    rw [← hs',mul_zero,exp_zero,mul_one] at eq
    exact (mul_lt_mul_of_pos_right hn (hw i)).not_ge (eq.symm.le.trans hl)
  obtain ⟨G,hi,hg,hx⟩ := he s hs _ (mul_pos hb (exp_pos _)).le (fun k => bound k s hs) i
  have hy : HasDerivAt (fun r => B*exp ((C+1)*r)*w i)
      ((C+1)*(B*exp ((C+1)*s))*w i) s := by
    convert (((hasDerivAt_exp _).comp s
      ((hasDerivAt_id' s).const_mul (C+1))).const_mul B).mul_const (w i) using 1
    · rfl
    ring
  have hz := (contact_error (hd s) hy hp hi hg eq
    (fun r hr => bound i r ⟨hr.1.le,hr.2.le.trans hs.2⟩)).trans hx
  exact (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right (lt_add_one C) (mul_pos hb (exp_pos _))) (hw i)).not_ge hz

end FCI.Radius
