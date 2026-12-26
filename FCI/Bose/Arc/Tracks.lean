module

public import FCI.Bose.Arc.Rapid

/-!
# Pairs of times, mixed differences and the inverse identity
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical.Arc
open Box Matrix Windows
variable {Ω : Type} [Windows Ω] {v w : Ω → ℝ} {s r C B : ℝ} {a b : Bool}
variable {A T M N : Bool → ArrayM Ω}

structure Track (b : Bool) (A : Bool → ArrayM Ω) : Prop where
  value : ∀ i, Rapid b 1 (A i)
  diff : Rapid b speed (A true - A false)

theorem Track.const {F : ArrayM Ω} (h : Rapid b 1 F) :
    Track b (fun _ => F) :=
  ⟨fun _ => h,by rw [sub_self]; exact .zero _ speed_nn⟩

theorem Track.one : Track false (1 : Bool → ArrayM Ω) := .const .one

theorem Track.zero (b : Bool) : Track b (0 : Bool → ArrayM Ω) :=
  .const (.zero b fun _ => zero_le_one)

theorem Track.sub (h : Track b A) (g : Track b T) : Track b (A-T) := by
  refine ⟨fun i => (h.value i).sub (g.value i),?_⟩
  simp only [Pi.sub_apply]
  rw [sub_sub_sub_comm]
  exact h.diff.sub g.diff

theorem Track.add (h : Track b A) (g : Track b T) : Track b (A+T) := by
  simpa using h.sub ((Track.zero b).sub g)

theorem Track.adj (h : Track b A) : Track b (star A) := by
  refine ⟨fun i => (h.value i).adj,?_⟩
  simpa only [Pi.star_apply,star_sub] using h.diff.adj

theorem Track.mul (h : Track a A) (g : Track b T) : Track (a || b) (A*T) := by
  refine ⟨fun i => (h.value i).mul_left (g.value i),?_⟩
  have he := (h.diff.mul_right (g.value true)).add ((h.value false).mul_left g.diff)
  rw [sub_mul,mul_sub,sub_add_sub_cancel] at he
  exact he

def Strong (A : Bool → ArrayM Ω) := ∀ i u, Coercive (A i u)

theorem Track.inv (h : Track false A) (ha : Strong A) : Track false A⁻¹ := by
  have hm (i : Bool) := (h.value i).inv (ha i)
  refine ⟨hm,?_⟩
  have he : Rapid false speed (A false - A true) := by
    simpa using (Rapid.zero false speed_nn).sub h.diff
  rw [Pi.inv_apply,Pi.inv_apply,inv_diff (ha true) (ha false)]
  exact ((hm true).mul_left he).mul_right (hm false)

theorem Track.inside (h : Track false A)
    (hz : ∀ k (u : Ω) (i j : Ix u), sep (center u) i.1 ≤ width u → A k u i j = 0) :
    Track true A := by
  refine ⟨fun k => (h.value k).inside (hz k),h.diff.inside ?_⟩
  intro u i j e
  rw [Pi.sub_apply,Matrix.sub_apply,hz _ _ _ _ e,hz _ _ _ _ e,sub_self]

structure Twin (A T : Bool → ArrayM Ω) : Prop where
  left : Track false A
  right : Track false T
  close : Track true (A-T)

theorem Twin.same (h : Track false A) : Twin A A :=
  ⟨h,h,by rw [sub_self]; exact .zero true⟩

theorem Twin.localize (h : Track false A) (g : Track false T)
    (hz : ∀ k (u : Ω) (i j : Ix u), sep (center u) i.1 ≤ width u → A k u i j = T k u i j) :
    Twin A T := by
  refine ⟨h,g,(h.sub g).inside ?_⟩
  intro k u i j e
  rw [Pi.sub_apply,Pi.sub_apply,Matrix.sub_apply,hz _ _ _ _ e,sub_self]

theorem Twin.adj (h : Twin A T) : Twin (star A) (star T) :=
  ⟨h.left.adj,h.right.adj,by rw [← star_sub]; exact h.close.adj⟩

theorem Twin.add (h : Twin A T) (g : Twin M N) : Twin (A+M) (T+N) := by
  refine ⟨h.left.add g.left,h.right.add g.right,?_⟩
  rw [add_sub_add_comm]; exact h.close.add g.close

theorem Twin.mul (h : Twin A T) (g : Twin M N) : Twin (A*M) (T*N) := by
  refine ⟨h.left.mul g.left,h.right.mul g.right,?_⟩
  have he := (h.close.mul g.left).add (h.right.mul g.close)
  rw [sub_mul,mul_sub,sub_add_sub_cancel] at he
  exact he

theorem Twin.inv (h : Twin A T) (ha : Strong A) (ht : Strong T) : Twin A⁻¹ T⁻¹ := by
  have h₁ := h.left.inv ha
  have h₂ := h.right.inv ht
  refine ⟨h₁,h₂,?_⟩
  have he : Track true (T-A) := by simpa using (Track.zero true).sub h.close
  rw [show A⁻¹-T⁻¹ = A⁻¹*(T-A)*T⁻¹ from funext fun i => inv_diff (ha i) (ht i)]
  exact (h₁.mul he).mul h₂

structure Calm (A : Bool → ArrayM Ω) : Prop where
  main : Track false A
  diff : Rapid true speed (A true-A false)

theorem Calm.const {F : ArrayM Ω} (h : Rapid false 1 F) : Calm (fun _ => F) :=
  ⟨.const h,by rw [sub_self]; exact .zero true speed_nn⟩

theorem Calm.zero : Calm (0 : Bool → ArrayM Ω) := .const (.zero _ fun _ => zero_le_one)

theorem Calm.perturb (h : Calm T) (g : Twin A T) : Calm A := by
  refine ⟨g.left,?_⟩
  have e := g.close.diff
  simp only [Pi.sub_apply] at e
  rw [sub_sub_sub_comm] at e
  simpa only [sub_add_cancel] using e.add h.diff

theorem Calm.mul (h : Calm A) (g : Calm T) : Calm (A*T) := by
  refine ⟨h.main.mul g.main,?_⟩
  have he := (h.diff.mul_right (g.main.value true)).add ((h.main.value false).mul_left g.diff)
  rw [sub_mul,mul_sub,sub_add_sub_cancel] at he
  exact he

theorem Calm.sub (h : Calm A) (g : Calm T) : Calm (A-T) := by
  refine ⟨h.main.sub g.main,?_⟩
  simp only [Pi.sub_apply]
  rw [sub_sub_sub_comm]
  exact h.diff.sub g.diff

end FCI.Bose.Canonical.Arc
