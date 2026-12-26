module

public import FCI.ShieldTest

/-!
# Avoiding the support of a local observable with the two ends of any hop
-/

@[expose] public section
noncomputable section
open Real
namespace FCI.Box.Mesh
open _root_.FCI.Frame

variable {L H : ℕ} [NeZero L] [NeZero H] {R : ℝ}

theorem separate_shift (hl : 30*R ≤ L) (hh : 30*R ≤ H) {k : ℕ}
    (hk : 2*R < k) (hk' : (k:ℝ) ≤ 12*R) (hr : 1 ≤ R) (y : Cell L H) :
    2*R < sep y (y+cellOf L H (k,0)) := by
  let a : Site := (k,0)
  let b := short (cellOf L H a)
  rw [sep,add_sub_cancel_left]
  change 2*R < ‖Z b‖
  by_contra! hn
  have he : cellOf L H (a-b) = 0 := by rw [map_sub,show cellOf L H b = _ from short_projects _,sub_self]
  have ha : ‖Z a‖ ≤ 2*k := by simpa [a,Harmonic.radius] using norm_radius a
  have hz : ‖Z (a-b)‖ < 30*R := by
    rw [sub_eq_add_neg,Z_add,Z_neg,← sub_eq_add_neg]
    linarith only [norm_sub_le (Z a) (Z b),ha,hn,hk',hr]
  have hab := sub_eq_zero.mp (cellOf_small he (hz.trans_le hl) (hz.trans_le hh))
  rw [← hab] at hn
  exact (not_le.mpr hk) (by simpa [a] using (component_bound a).1.trans hn)

theorem avoid (hl : 30*R ≤ L) (hh : 30*R ≤ H) (hr : 1 ≤ R) (x y z : Cell L H) :
    ∃ a : Site, R < sep x (y+cellOf L H (3 • a)) ∧ R < sep x (z+cellOf L H (3 • a)) := by
  let k := ⌈R⌉₊
  let a : Site := (k,0)
  let b := cellOf L H (3 • a)
  have hk : R ≤ (k:ℝ) := Nat.le_ceil _
  have hk' : (k:ℝ) < R+1 := Nat.ceil_lt_add_one (zero_le_one.trans hr)
  have e₁ : b = cellOf L H (↑(3*k:ℕ),0) := by
    unfold b a
    congr 1
  have e₂ : b+b = cellOf L H (↑(6*k:ℕ),0) := by
    rw [e₁,← map_add]
    congr 1
    ext <;> simp
    ring
  have one (u : Cell L H) : 2*R < sep u (u+b) := by
    rw [e₁]
    exact separate_shift hl hh (by push_cast; linarith) (by push_cast; linarith) hr _
  have two (u : Cell L H) : 2*R < sep u (u+(b+b)) := by
    rw [e₂]
    exact separate_shift hl hh (by push_cast; linarith) (by push_cast; linarith) hr _
  have f (u v : Cell L H) (h : 2*R < sep u v) : R < sep x u ∨ R < sep x v := by
    by_contra! he
    linarith only [he.1,he.2,sep_tri u x v,sep_symm x u,h]
  have g (u : Cell L H) := f _ _ (one u)
  have q (u : Cell L H) := f _ _ (two u)
  have e (u : Cell L H) : R < sep x (u+b) ∨ R < sep x (u+(b+b)) := by
    rw [← add_assoc]
    exact g _
  have ht : (R < sep x y ∧ R < sep x z) ∨ (R < sep x (y+b) ∧ R < sep x (z+b)) ∨
      (R < sep x (y+(b+b)) ∧ R < sep x (z+(b+b))) := by
    by_cases hy : R < sep x y
    · by_cases hz : R < sep x z
      · exact Or.inl ⟨hy,hz⟩
      rcases e y with h|h
      · exact Or.inr (Or.inl ⟨h,(g z).resolve_left hz⟩)
      · exact Or.inr (Or.inr ⟨h,(q z).resolve_left hz⟩)
    rcases e z with h|h
    · exact Or.inr (Or.inl ⟨(g y).resolve_left hy,h⟩)
    · exact Or.inr (Or.inr ⟨(q y).resolve_left hy,h⟩)
  rcases ht with h|h|h
  · exact ⟨0,by simpa using h⟩
  · exact ⟨a,h⟩
  · exact ⟨a+a,by rw [smul_add,map_add]; exact h⟩

end FCI.Box.Mesh
