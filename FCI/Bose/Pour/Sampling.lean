module

public import FCI.Bose.Pour.Census
public import FCI.Bose.Sites
public import FCI.LocalShift

/-!
# A full sampling lattice over the coarse lattice of physical cells
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Pour
open Fock Box MeasureTheory
open _root_.FCI.Frame
variable {L H n m : ℕ} {θ : Twist} {z w c : ℂ} {r R : ℝ} {ψ : Space L H}
open Grid
open scoped Fin.CommRing
variable [NeZero L] [NeZero H]

def coarse (s : Site) : Site := (s.1 / 2,s.2)
def slot (s : Site) : Fin 2 := ⟨(s.1 % 2).toNat,by omega⟩
def pick (x : Cell L H) (s : Site) : Orb (Cell L H) := (land x (coarse s),slot s)
def place (p : Site × Fin 2) := point p.2 + wide p.1

theorem place_inj : Function.Injective place := by
  intro p q h
  have he := congrArg Z h
  rw [place,place,Z_add,Z_add] at he
  exact Prod.ext (point_injection _ _ _ _ he).1 (point_injection _ _ _ _ he).2

theorem pick_place (x : Cell L H) (p : Site × Fin 2) :
    pick x (place p) = (land x p.1,p.2) := by
  have hc : coarse (place p) = p.1 := by
    ext <;> simp [coarse,place,point,wide]; omega
  have h : slot (place p) = p.2 := by
    ext; simp [slot,place,point,wide]; omega
  rw [pick,hc,h]

theorem reconstruct (s : Site) : subsite (slot s) + pos (coarse s) = Z s := by
  rw [subsite,pos,← Z_add]
  congr 1
  ext <;> simp [slot,point,coarse,wide]; omega

theorem pos_bound (s : Site) : ‖pos s‖ ≤ 3 * ‖Z s‖ := by
  have h : (m (wide s):ℝ) ≤ 9 * (m s:ℝ) := by
    have hu : (m (wide s):ℤ) ≤ 9 * (m s:ℤ) := by
      rw [m_cast,m_cast]
      simp only [wide,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
      nlinarith [sq_nonneg (s.1 + s.2)]
    exact_mod_cast hu
  apply le_of_sq_le_sq _ (by positivity)
  rw [pos,Z_norm,mul_pow,Z_norm]
  linarith [mul_le_mul_of_nonneg_left h g_pos.le]

theorem slot_bound (α : Fin 2) : ‖subsite α‖ ≤ 2 := by
  apply le_of_sq_le_sq _ (by norm_num)
  rw [subsite,Z_norm]
  fin_cases α <;> norm_num [point,Frame.m]; linarith [g_bounds.2]

theorem log_half (hc : c ∉ Set.range Z) (s : Site) (h : 2*dist c (Z s) ≤ R) :
    1/2 ≤ logWeight c R (Z s) := by
  have hp := dist_pos.mpr (show c ≠ Z s from fun he => hc ⟨s,he.symm⟩)
  rw [logWeight,← dist_eq_norm,← div_eq_mul_inv]
  have hh : 2 ≤ R / dist c (Z s) := (le_div_iff₀ hp).mpr h
  have ht := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  exact le_trans (by norm_num at ht; linarith : 1/2 ≤ log 2)
    (log_le_log (by norm_num) hh)

theorem place_dist (hr : 2 ≤ r) (hc : ‖c‖ ≤ r) {p : Site × Fin 2}
    (hp : p ∈ disk 0 r ×ˢ univ) :
    2 * dist c (Z (place p)) ≤ 10*r := by
  have hu := mem_disk.mp (mem_product.mp hp).1
  rw [dist_zero_left] at hu
  rw [place,Z_add,dist_eq_norm]
  have hv : ‖Z (point p.2) + Z (wide p.1)‖ ≤ 2 + 3*r :=
    (norm_add_le ..).trans (add_le_add (slot_bound _) ((pos_bound _).trans (by gcongr)))
  linarith [norm_sub_le c (Z (point p.2)+Z (wide p.1))]

end FCI.Bose.Pour
