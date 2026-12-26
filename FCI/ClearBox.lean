module

public import FCI.ProbeCross

/-!
# Boxes avoiding the twist seams, in the physical cell coordinates
-/

@[expose] public section
noncomputable section
open Real
open scoped Fin.CommRing
namespace FCI.Box.Mesh
open _root_.FCI.Frame

variable {L H : ℕ} [NeZero L] [NeZero H] {x y : Cell L H} {m R : ℝ}

def Fits (L H : ℕ) (z : Site) :=
  (0 ≤ z.1 ∧ z.1 < L) ∧ (0 ≤ z.2 ∧ z.2 < H)

def Clear (x : Cell L H) (m : ℝ) :=
  ∀ z : Site, (z.1.natAbs:ℝ) ≤ m → (z.2.natAbs:ℝ) ≤ m → Fits L H (loc x + z)

theorem Fits.resolve {z : Site} (h : Fits L H z) : loc (cellOf L H z) = z := by
  have one {n : ℕ} [NeZero n] {k : ℤ} (hk : 0 ≤ k ∧ k < n) :
      ((k : Fin n).val:ℤ) = k := by
    rw [Fin.val_intCast,Int.emod_eq_of_lt hk.1 hk.2,Int.toNat_of_nonneg hk.1]
  exact Prod.ext (one h.1) (one h.2)

theorem Clear.loc_add (h : Clear x m) (z : Site)
    (ha : (z.1.natAbs:ℝ) ≤ m) (hb : (z.2.natAbs:ℝ) ≤ m) :
    loc (x + cellOf L H z) = loc x + z := by
  have he := (h z ha hb).resolve
  rwa [map_add,cellOf_loc] at he

theorem Clear.near (h : Clear x (R+m)) (hm : 0 ≤ m) (hd : sep x y ≤ R) : Clear y m := by
  let z := short (y-x)
  have he : loc y = loc x + z := by
    have ht := h.loc_add z (((component_bound z).1.trans hd).trans (le_add_of_nonneg_right hm))
      (((component_bound z).2.trans hd).trans (le_add_of_nonneg_right hm))
    rwa [show cellOf L H z = y-x from short_projects _,add_sub_cancel] at ht
  have ha {a b : ℤ} (hu : (a.natAbs:ℝ) ≤ R) (hv : (b.natAbs:ℝ) ≤ m) :
      ((a+b).natAbs:ℝ) ≤ R+m := by
    exact le_trans (by exact_mod_cast Int.natAbs_add_le a b : ((a+b).natAbs:ℝ) ≤
      a.natAbs + (b.natAbs:ℝ)) (add_le_add hu hv)
  intro w hw hw'
  rw [he,add_assoc]
  exact h _ (ha ((component_bound z).1.trans hd) hw) (ha ((component_bound z).2.trans hd) hw')

end FCI.Box.Mesh
