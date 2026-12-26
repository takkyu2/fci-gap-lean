module

public import FCI.GridGain

/-!
# Resolving a lattice point into a physical cell and a winding
-/

@[expose] public section
noncomputable section
open Finset
open scoped Fin.CommRing
namespace FCI.Box
open _root_.FCI.Frame

variable {L H : ℕ} [NeZero L] [NeZero H]

def cellOf (L H : ℕ) [NeZero L] [NeZero H] : Site →+ Cell L H where
  toFun z := ((z.1 : Fin L), (z.2 : Fin H))
  map_zero' := by simp
  map_add' z s := Prod.ext (Int.cast_add _ _) (Int.cast_add _ _)

@[simp] theorem cellOf_loc (x : Cell L H) : cellOf L H (loc x) = x := by
  change (((x.1.val:ℤ) : Fin L), ((x.2.val:ℤ) : Fin H)) = x
  simp [Fin.cast_val_eq_self]

@[simp] theorem cellOf_turn (j : Site) : cellOf L H (turn L H j) = 0 := by
  apply Prod.ext <;> simp [cellOf,turn]

def wind (L H : ℕ) (z : Site) : Site := (z.1 / L,z.2 / H)

theorem resolve (L H : ℕ) [NeZero L] [NeZero H] (z : Site) :
    loc (cellOf L H z) + turn L H (wind L H z) = z := by
  have one {n : ℕ} [NeZero n] (x : ℤ) :
      (↑(x : Fin n).val:ℤ) + (n:ℤ)*(x/n) = x := by
    rw [Fin.val_intCast,Int.toNat_of_nonneg (Int.emod_nonneg x (by exact_mod_cast NeZero.ne n)),
      Int.emod_add_mul_ediv]
  exact Prod.ext (one _) (one _)

theorem resolve_eq {x : Cell L H} {z : Site} (h : cellOf L H z = x) :
    ∃ j, loc x + turn L H j = z := ⟨wind L H z,by rw [← h,resolve]⟩

theorem arise (x : Cell L H) (z : Site) :
    ∃ j, loc (x+cellOf L H z) + turn L H j = loc x + z :=
  resolve_eq (by rw [map_add,cellOf_loc])

omit [NeZero L] [NeZero H] in
theorem component_bound (z : Site) :
    (z.1.natAbs:ℝ) ≤ ‖Z z‖ ∧ (z.2.natAbs:ℝ) ≤ ‖Z z‖ := by
  have one (u : ℤ) (h : 3*(u.natAbs:ℤ)^2 ≤ 4*(m z:ℤ)) : (u.natAbs:ℝ) ≤ ‖Z z‖ := by
    have ht : 3*(u.natAbs:ℝ)^2 ≤ 4*(m z:ℝ) := by exact_mod_cast h
    have hh := mul_le_mul_of_nonneg_right g_bounds.1.le (Nat.cast_nonneg (α := ℝ) (m z))
    nlinarith [Z_norm z,norm_nonneg (Z z)]
  exact ⟨one _ (coordinate z).1,one _ (coordinate z).2⟩

theorem cellOf_small {z : Site} (h : cellOf L H z = 0)
    (hl : ‖Z z‖ < L) (hh : ‖Z z‖ < H) : z = 0 := by
  obtain ⟨j,hj⟩ := resolve_eq h
  have he : loc (0 : Cell L H) = 0 := by simp [loc]
  rw [he,zero_add] at hj
  have ha : (L:ℤ) ∣ z.1 := ⟨j.1,(congrArg Prod.fst hj).symm⟩
  have hb : (H:ℤ) ∣ z.2 := ⟨j.2,(congrArg Prod.snd hj).symm⟩
  exact Prod.ext (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ha
    (by simpa using Nat.cast_lt.mp ((component_bound z).1.trans_lt hl)))
    (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hb
    (by simpa using Nat.cast_lt.mp ((component_bound z).2.trans_lt hh)))

theorem disk_injective (x : Cell L H) (c : ℂ) {R : ℝ} (hl : 2*R < L) (hh : 2*R < H) :
    Set.InjOn (fun z => x+cellOf L H z) ↑(Grid.disk c R) := by
  intro z hz w hw h
  have he : cellOf L H (z-w) = 0 := by rw [map_sub,add_left_cancel h,sub_self]
  have ht : ‖Z (z-w)‖ ≤ 2*R := by
    rw [sub_eq_add_neg,Z_add,Z_neg,← sub_eq_add_neg,← dist_eq_norm]
    have ha := Grid.mem_disk.mp hz
    have hb := Grid.mem_disk.mp hw
    rw [dist_comm] at ha
    exact (dist_triangle _ c _).trans (by linarith)
  exact sub_eq_zero.mp (cellOf_small he (ht.trans_lt hl) (ht.trans_lt hh))

end FCI.Box
