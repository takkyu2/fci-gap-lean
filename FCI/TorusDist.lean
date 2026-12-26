module

public import FCI.Wrap
public import FCI.Harmonic

/-!
# Shortest distance in the triangular lattice, including windings
-/

@[expose] public section
noncomputable section
open Real Finset
namespace FCI.Box
open _root_.FCI.Frame

variable {L H : ℕ} [NeZero L] [NeZero H]

theorem short_exists (x : Cell L H) :
    ∃ z, cellOf L H z = x ∧ ∀ u, cellOf L H u = x → ‖Z z‖ ≤ ‖Z u‖ := by
  classical
  have h : ∃ k, ∃ z, cellOf L H z = x ∧ m z = k := ⟨_,loc x,cellOf_loc x,rfl⟩
  obtain ⟨z,hz,he⟩ := Nat.find_spec h
  refine ⟨z,hz,fun u hu => ?_⟩
  have ht : m z ≤ m u := he.le.trans (Nat.find_min' h ⟨u,hu,rfl⟩)
  have hr : ‖Z z‖^2 ≤ ‖Z u‖^2 := by
    rw [Z_norm,Z_norm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht) g_pos.le
  nlinarith [norm_nonneg (Z z),norm_nonneg (Z u)]

def short (x : Cell L H) := (short_exists x).choose

@[simp] theorem short_projects (x : Cell L H) : cellOf L H (short x) = x :=
  (short_exists x).choose_spec.1

theorem short_inj : Function.Injective (short (L := L) (H := H)) :=
  Function.LeftInverse.injective short_projects

def sep (x y : Cell L H) := ‖Z (short (y-x))‖

theorem sep_le {x y : Cell L H} {u : Site} (hu : cellOf L H u = y-x) :
    sep x y ≤ ‖Z u‖ := (short_exists (y-x)).choose_spec.2 _ hu

theorem sep_nn (x y : Cell L H) : 0 ≤ sep x y := norm_nonneg _

@[simp] theorem sep_self (x : Cell L H) : sep x x = 0 :=
  le_antisymm ((sep_le (u := 0) (by rw [map_zero,sub_self])).trans (by simp)) (sep_nn _ _)

theorem sep_symm (x y : Cell L H) : sep x y = sep y x := by
  have h (u v : Cell L H) : sep u v ≤ sep v u :=
    (sep_le (u := -short (u-v)) (by rw [map_neg,short_projects,neg_sub])).trans (by simp [sep])
  exact le_antisymm (h _ _) (h _ _)

theorem sep_tri (x y z : Cell L H) : sep x z ≤ sep x y + sep y z := by
  apply (sep_le (u := short (y-x) + short (z-y)) (by rw [map_add,short_projects,short_projects]; abel)).trans
  rw [Z_add]
  exact norm_add_le _ _

theorem sep_add (x y z : Cell L H) : sep (x+z) (y+z) = sep x y := by
  rw [sep,sep,add_sub_add_right_eq_sub]

omit [NeZero L] [NeZero H] in
theorem norm_radius (z : Site) : ‖Z z‖ ≤ 2 * (Harmonic.radius z:ℝ) := by
  have h : m z ≤ (Harmonic.radius z)^2 := by
    have ht := le_abs_self (z.1*z.2)
    rw [abs_mul,← Int.natCast_natAbs,← Int.natCast_natAbs] at ht
    have he : (m z:ℤ) ≤ (Harmonic.radius z:ℤ)^2 := by
      rw [m_cast,Harmonic.radius,Nat.cast_add,Int.natCast_natAbs,Int.natCast_natAbs]
      rw [Int.natCast_natAbs,Int.natCast_natAbs] at ht
      nlinarith [sq_abs z.1,sq_abs z.2,mul_nonneg (abs_nonneg z.1) (abs_nonneg z.2)]
    exact_mod_cast he
  have hm : (m z:ℝ) ≤ (Harmonic.radius z:ℝ)^2 := by exact_mod_cast h
  have hh := mul_le_mul_of_nonneg_right g_bounds.2.le (Nat.cast_nonneg (α := ℝ) (m z))
  nlinarith [Z_norm z,norm_nonneg (Z z)]

omit [NeZero L] [NeZero H] in
theorem radius_norm (z : Site) : (Harmonic.radius z:ℝ) ≤ 2 * ‖Z z‖ := by
  rw [Harmonic.radius,Nat.cast_add]
  linarith [(component_bound z).1,(component_bound z).2]

end FCI.Box
