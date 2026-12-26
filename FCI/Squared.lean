module

public import FCI.Sections

/-!
# Specified zeros and comparison of squares
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.Box
open _root_.FCI.Frame
variable {L H : ℕ} {θ : Twist} {f g : ℂ → ℂ} {α : Type} {t : α → ℂ} {b : α → ℕ}

/-- Zero jets at a finite family of points and all of their translates. -/
def Vanishes (L H : ℕ) (t : α → ℂ) (b : α → ℕ) (f : ℂ → ℂ) :=
  ∀ x j k, k < b x → iteratedDeriv k f (t x+offset L H j) = 0

theorem Vanishes.slide {u : ℂ} (h : Vanishes L H (fun x => t x+u) b f)
    (hf : Differentiable ℂ f) : Vanishes L H t b (Box.slide u f) := by
  intro x j k hk
  have hd : Differentiable ℂ (fun z => f (z+u)) := hf.comp (differentiable_id.add_const u)
  unfold Box.slide
  rw [iteratedDeriv_fun_mul (amp_diff u).contDiff.contDiffAt hd.contDiff.contDiffAt]
  refine sum_eq_zero fun i _ => ?_
  rw [iteratedDeriv_comp_add_const]
  dsimp only
  rw [add_right_comm (t x),h x j _ (by omega),mul_zero]

theorem Vanishes.scaled_square (h : Vanishes L H t b f)
    (hf : Differentiable ℂ f) (a : ℂ) :
    Vanishes L H t (fun x => 2*b x) (fun z => (a*f z)^2) := by
  intro x j k hk
  dsimp only at hk
  simp only [sq]
  have hd := hf.const_mul a
  rw [iteratedDeriv_fun_mul hd.contDiff.contDiffAt hd.contDiff.contDiffAt]
  refine sum_eq_zero fun i _ => ?_
  rw [iteratedDeriv_const_mul _ hf.contDiff.contDiffAt,
    iteratedDeriv_const_mul _ hf.contDiff.contDiffAt]
  by_cases hi : i < b x
  · rw [h x j _ hi,mul_zero,mul_zero,zero_mul]
  · rw [h x j (k-i) (by omega),mul_zero,mul_zero]

theorem Vanishes.sub (h : Vanishes L H t b f) (h' : Vanishes L H t b g)
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) :
    Vanishes L H t b (f-g) := by
  intro x j k hk
  rw [iteratedDeriv_sub hf.contDiff.contDiffAt hg.contDiff.contDiffAt, h x j k hk,
    h' x j k hk,sub_zero]

theorem Vanishes.degree [NeZero L] [NeZero H] [Fintype α]
    (h : Vanishes L H t b f) {p : ℕ} (ht : Distinct L H t) (hb : ∀ x, 0 < b x)
    (hf : Differentiable ℂ f) (hc : Growth p f) (hne : f ≠ 0) :
    ∑ x, b x ≤ p * (L*H) := by
  obtain ⟨c,hc'⟩ : ∃ c, f c ≠ 0 := by
    by_contra! he
    exact hne (funext he)
  have hz : AtMarks L H t f (ContinuousLinearMap.id ℂ ℂ) b := h
  have hh := degree_marks ht (Nat.cast_nonneg p) hf (c := c)
    (l := ContinuousLinearMap.id ℂ ℂ) hc' hc hb hz
  exact_mod_cast hh

def deltaSq (f g : ℂ → ℂ) (c : ℂ) : ℂ → ℂ :=
  (fun z => (g c*f z)^2) - (fun z => (f c*g z)^2)

theorem deltaSq_diff (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (c : ℂ) :
    Differentiable ℂ (deltaSq f g c) :=
  ((hf.const_mul _).pow _).sub ((hg.const_mul _).pow _)

theorem deltaSq_rule [NeZero L] [NeZero H] (hf : Section L H θ f) (hg : Section L H θ g)
    (c z : ℂ) (j : Site) :
    deltaSq f (slide (halfStep L H) g) c (z+offset L H j) =
    twistFactor θ L H j z ^ 2 * deltaSq f (slide (halfStep L H) g) c z := by
  rw [deltaSq, Pi.sub_apply, Pi.sub_apply, hf.rule,step_rule hg]
  have hh : ((-1:ℂ)^j.1)^2 = 1 := by
    rw [sq,← mul_zpow];simp
  simp only [mul_pow,hh]
  ring

theorem deltaSq_zero [NeZero L] [NeZero H] [Fintype α] (ht : Distinct L H t)
    (hb : ∀ x, 0 < b x) (hs : ∑ x, b x = L*H)
    (hf : Section L H θ f) (hg : Section L H θ g)
    (hu : Vanishes L H t b f)
    (hv : Vanishes L H (fun x => t x+halfStep L H) b g)
    {c : ℂ} (hc : f c ≠ 0) : deltaSq f (slide (halfStep L H) g) c = 0 := by
  let G := slide (halfStep L H) g
  let d := deltaSq f G c
  have hd : Differentiable ℂ d := deltaSq_diff hf.entire (slide_diff hg.entire _) c
  have ht' : Fresh L H t c := by
    intro x j e
    apply hc
    rw [e]
    simpa using hu x j 0 (hb x)
  have hz : Vanishes L H t (fun x => 2*b x) d :=
    (hu.scaled_square hf.entire (G c)).sub
      ((hv.slide hg.entire).scaled_square (slide_diff hg.entire _) (f c))
      ((hf.entire.const_mul _).pow _) (((slide_diff hg.entire _).const_mul _).pow _)
  have hz' : Vanishes L H (extend t c) (extend (fun x => 2*b x) 1) d := by
    rintro (_|x) j k hk
    · change k < 1 at hk
      have he : k = 0 := by omega
      rw [he, iteratedDeriv_zero,extend]
      unfold d G
      rw [deltaSq_rule hf hg]
      simp [deltaSq,mul_comm]
    · exact hz x j k hk
  have he : ∀ j z, d (z+Z (turn L H j)) = twistFactor θ L H j z^2 • d z :=
    fun j z => deltaSq_rule hf hg c z j
  have hen := growth_of_periods hd.continuous (covariant θ 2 he)
  by_contra hne
  have hn := hz'.degree (ht.extend ht') (by
    rintro (_|x)
    · exact Nat.zero_lt_succ _
    · exact Nat.mul_pos (by decide) (hb x)) hd hen hne
  rw [Fintype.sum_option] at hn
  simp only [extend, ← mul_sum,hs] at hn
  omega

end FCI.Box
