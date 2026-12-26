module

public import FCI.Bose.Arc.Windows

/-!
# The algebra of errors exponentially small in a window
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical.Arc
open Box Matrix Windows
variable {Ω : Type} [Windows Ω] {v w : Ω → ℝ} {s r C B : ℝ} {a b : Bool}
variable {A T : ArrayM Ω}

def Rapid (b : Bool) (w : Ω → ℝ) (A : ArrayM Ω) :=
  (∀ u, 0 ≤ w u) ∧ ∃ r > 0, ∃ C ≥ 0, Spread b w r C A

theorem Rapid.of_fast (hw : ∀ u, 0 ≤ w u) (hr : 0 < r) (hc : 0 ≤ C)
    (h : ∀ u, Fast r (C*w u) (A u)) : Rapid false w A :=
  ⟨hw,r,hr,C,hc,h⟩

theorem Rapid.of_plain (hr : 0 < r) (hc : 0 ≤ C)
    (h : ∀ u, Fast r C (A u)) : Rapid false 1 A :=
  .of_fast (fun _ => zero_le_one) hr hc fun u => by simpa using h u

theorem Rapid.zero (b : Bool) (hw : ∀ u, 0 ≤ w u) : Rapid b w 0 := by
  refine ⟨hw,1,one_pos,0,le_rfl,fun u i j => ?_⟩
  simp

theorem Rapid.one : Rapid false 1 (1 : ArrayM Ω) := by
  refine .of_plain one_pos zero_le_one fun u i j => ?_
  rw [Pi.one_apply,Matrix.one_apply]
  split
  next h => subst i; simp [decay,sep_self]
  next => simpa only [norm_zero,one_mul] using (decay_pos (1:ℝ) i.1 j.1).le

theorem Rapid.sub (h : Rapid b w A) (g : Rapid b w T) : Rapid b w (A-T) := by
  obtain ⟨hw,r,hr,C,hc,h⟩ := h
  obtain ⟨_,s,hs,B,hb,g⟩ := g
  refine ⟨hw,min r s,lt_min hr hs,C+B,add_nonneg hc hb,fun u i j => ?_⟩
  rw [Pi.sub_apply,Matrix.sub_apply,add_mul,add_mul]
  exact (norm_sub_le ..).trans (add_le_add (h.mono (min_le_left r s) hc hw u i j)
    (g.mono (min_le_right r s) hb hw u i j))

theorem Rapid.add (h : Rapid b w A) (g : Rapid b w T) : Rapid b w (A+T) := by
  simpa using h.sub ((Rapid.zero b g.1).sub g)

theorem Rapid.adj (h : Rapid b w A) : Rapid b w (star A) := by
  obtain ⟨hw,r,hr,C,hc,h⟩ := h
  exact ⟨hw,r,hr,C,hc,h.adj⟩

theorem Rapid.mul (h : Rapid a v A) (g : Rapid b w T) : Rapid (a || b) (v*w) (A*T) := by
  obtain ⟨hv,r,hr,C,hc,h⟩ := h
  obtain ⟨hw,s,hs,B,hb,g⟩ := g
  have ht := lt_min hr hs
  exact ⟨fun u => mul_nonneg (hv u) (hw u),_,half_pos ht,_,
    mul_nonneg (mul_nonneg hc hb) (rowSum_nn zero_le_one),
    (h.mono (min_le_left r s) hc hv).prod (g.mono (min_le_right r s) hb hw) ht hc hb hv hw⟩

theorem Rapid.mul_left (h : Rapid a 1 A) (g : Rapid b w T) : Rapid (a || b) w (A*T) := by
  simpa only [one_mul] using h.mul g

theorem Rapid.mul_right (h : Rapid a v A) (g : Rapid b 1 T) : Rapid (a || b) v (A*T) := by
  simpa only [mul_one] using h.mul g

theorem Rapid.relax (h : Rapid b w A) : Rapid false w A := by
  obtain ⟨hw,r,hr,C,hc,h⟩ := h
  exact .of_fast hw hr hc (h.fast hr.le hc hw)

theorem Rapid.inside (h : Rapid false w A)
    (hz : ∀ (u : Ω) (i j : Ix u), sep (center u) i.1 ≤ width u → A u i j = 0) :
    Rapid true w A := by
  obtain ⟨hw,r,hr,C,hc,h⟩ := h
  refine ⟨hw,r,hr,C,hc,fun u i j => ?_⟩
  by_cases e : sep (center u) i.1 ≤ width u
  · rw [hz u i j e,norm_zero]; exact mul_nonneg (mul_nonneg hc (hw u)) (exp_pos _).le
  have hd : depth u i.1 = 0 := max_eq_right (sub_nonpos.mpr (le_of_not_ge e))
  have hh := depth_le u j.1 i.1
  rw [hd,add_zero,sep_symm] at hh
  rw [reach,ite_eq_left rfl,hd,max_eq_left (max_le (sep_nn ..) hh)]
  exact h u i j

theorem Rapid.inv (h : Rapid false 1 A) (ha : ∀ u, Coercive (A u)) :
    Rapid false 1 A⁻¹ := by
  obtain ⟨hw,r,hr,C,hc,h⟩ := h
  obtain ⟨s,hs,hb,hd⟩ := weight_rate hr hc
  refine .of_plain hs (by norm_num : (0:ℝ) ≤ 4) fun u => ?_
  have e : Fast r C (A u) := by simpa using h.fast hr.le hc hw u
  exact e.inv (ha u) hr hc hs hb hd

theorem inv_diff (ha : ∀ u, Coercive (A u)) (ht : ∀ u, Coercive (T u)) :
    A⁻¹ - T⁻¹ = A⁻¹ * (T-A) * T⁻¹ := by
  have hu : A⁻¹ * A = 1 := funext fun u =>
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (ha u).unit)
  have hv : T * T⁻¹ = 1 := funext fun u =>
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (ht u).unit)
  rw [mul_sub,sub_mul,hu,one_mul,mul_assoc,hv,mul_one]

end FCI.Bose.Canonical.Arc
