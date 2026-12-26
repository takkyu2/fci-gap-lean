module

public import FCI.Squared

/-!
# Uniqueness for one of two translates of a complete set of jets
-/

@[expose] public section
noncomputable section
open Finset Filter
namespace FCI.Box
open _root_.FCI.Frame

variable {L H : ℕ} {θ : Twist} {f g : ℂ → ℂ} {α : Type} {t : α → ℂ} {b : α → ℕ}

theorem square_rigidity {c : ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (he : deltaSq f g c = 0) (hc : f c ≠ 0) (hn : g ≠ 0) :
    g c ≠ 0 ∧ ∀ z, g c*f z = f c*g z := by
  have hx (z : ℂ) : (g c*f z)^2 = (f c*g z)^2 :=
    sub_eq_zero.mp (congrFun he z)
  have hp : g c ≠ 0 := by
    intro h
    apply hn
    funext z
    simpa [h,hc] using (hx z).symm
  let A := fun z => g c*f z
  let B := fun z => f c*g z
  have hA : AnalyticOnNhd ℂ A Set.univ := fun z _ => (hf.const_mul _).analyticAt z
  have hB : AnalyticOnNhd ℂ B Set.univ := fun z _ => (hg.const_mul _).analyticAt z
  have h0 : A c + B c ≠ 0 := by
    unfold A B
    rw [mul_comm (f c),← two_mul]
    exact mul_ne_zero (by norm_num) (mul_ne_zero hp hc)
  have ha := ((hA c (Set.mem_univ _)).continuousAt.add
    (hB c (Set.mem_univ _)).continuousAt).eventually_ne h0
  have hh : A = B := by
    apply hA.eq_of_eventuallyEq hB (z₀ := c)
    filter_upwards [ha] with z hz
    have h' : (A z-B z)*(A z+B z) = 0 := by
      unfold A B
      linear_combination hx z
    exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_right hz)
  exact ⟨hp,fun z => congrFun hh z⟩

def Determines (L H : ℕ) (θ : Twist) (t : α → ℂ) (b : α → ℕ) : Prop :=
  ∀ f, Section L H θ f → Vanishes L H t b f → f = 0

theorem Distinct.translate (ht : Distinct L H t) (u : ℂ) :
    Distinct L H (fun x => t x+u) := by
  intro x y i j h
  dsimp only at h
  exact ht (i := i) (j := j) (by linear_combination h)

variable [NeZero L] [NeZero H] [Fintype α]

theorem either_determines (θ : Twist) (ht : Distinct L H t)
    (hb : ∀ x, 0 < b x) (hs : ∑ x, b x = L*H) :
    Determines L H θ t b ∨ Determines L H θ (fun x => t x + halfStep L H) b := by
  by_cases h : Determines L H θ t b
  · exact Or.inl h
  right
  unfold Determines at h
  push Not at h
  obtain ⟨f,hf,hu,hn⟩ := h
  obtain ⟨c,hc⟩ : ∃ c, f c ≠ 0 := by
    by_contra! he
    exact hn (funext he)
  intro g hg hv
  by_contra hne
  have he := deltaSq_zero ht hb hs hf hg hu hv hc
  obtain ⟨h0,h1⟩ := square_rigidity hf.entire (slide_diff hg.entire _) he hc (slide_ne hne)
  have h2 := h1 (c + offset L H (1,0))
  rw [hf.rule, step_rule hg] at h2
  let A := twistFactor θ L H (1,0) c
  let B := slide (halfStep L H) g c
  have hz : 2*A*B*f c = 0 := by
    change B*(A*f c) = f c*((-1:ℂ)^(1:ℤ)*A*B) at h2
    rw [zpow_one] at h2
    linear_combination h2
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (twist_ne _ _ _ _ _)) h0) hc) hz

theorem determines (θ : Twist) (ht : Distinct L H t)
    (hb : ∀ x, 0 < b x) (hs : ∑ x, b x = L*H) :
    ∃ u : α → ℂ, Distinct L H u ∧ Determines L H θ u b := by
  rcases either_determines θ ht hb hs with h|h
  · exact ⟨t,ht,h⟩
  · exact ⟨_,ht.translate _,h⟩

end FCI.Box
