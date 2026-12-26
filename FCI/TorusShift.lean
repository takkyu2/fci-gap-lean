module

public import FCI.Monomial

/-!
# Twisted lattice translations of the physical low-band projector
-/

@[expose] public section
noncomputable section
open Finset Matrix
namespace FCI.Box
open Fock _root_.FCI.Frame

variable {L H : ℕ} [NeZero L] [NeZero H]

def shiftCell (u : Cell L H) : Equiv.Perm (Orb (Cell L H)) :=
  Equiv.prodCongr (Equiv.addRight u) (Equiv.refl _)

theorem shiftCell_at (u : Cell L H) (x : Orb (Cell L H)) :
    shiftCell u x = (x.1+u,x.2) := rfl

def jumpCell (u : Cell L H) (x : Cell L H) : Site :=
  loc (x+u) - loc x - loc u

theorem jumpCell_turn (u x : Cell L H) : ∃ j, jumpCell u x = turn L H j := by
  have one {n : ℕ} [NeZero n] (a b : Fin n) :
      ((a+b).val:ℤ) - a.val - b.val =
        (n:ℤ) * (-(↑((a.val+b.val)/n):ℤ)) := by
    rw [Fin.val_add,mul_neg,← Nat.cast_mul]
    have he := Nat.mod_add_div (a.val+b.val) n
    omega
  exact ⟨(-(↑((x.1.val + u.1.val)/L):ℤ),-(↑((x.2.val + u.2.val)/H):ℤ)),
    Prod.ext (one x.1 u.1) (one x.2 u.2)⟩

def border (t : Twist) (u : Cell L H) (x : Orb (Cell L H)) :=
  chi t (0 : Cell L H) (jumpCell u x.1)

theorem border_norm (t : Twist) (u : Cell L H) (x : Orb (Cell L H)) : ‖border t u x‖ = 1 := by
  rw [border,chi,norm_mul,cis_norm,cis_norm,one_mul]

theorem border_eq (t : Twist) (u k : Cell L H) (x : Orb (Cell L H)) :
    border t u x = chi t k (jumpCell u x.1) := by
  obtain ⟨j,hj⟩ := jumpCell_turn u x.1
  rw [border,hj]
  simp only [chi,turn,wind_cis]

theorem twisted_row (t : Twist) (u : Cell L H) (A : ℝ → ℝ → Two) (i j : Orb (Cell L H)) :
    fold L H t A i j * border t u j =
    border t u i * fold L H t A (shiftCell u i) (shiftCell u j) := by
  obtain ⟨x,p⟩ := i
  obtain ⟨y,q⟩ := j
  rw [fold_entry,shiftCell_at,shiftCell_at,fold_entry]
  change _ = border t u (x,p) * ((scale L H:ℂ)^2 * ∑ k,
    chi t k (-loc (x+u)+loc (y+u)) * fibre t A k p q)
  rw [mul_assoc,mul_left_comm (border _ _ _)]
  congr 1
  rw [sum_mul,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [border_eq _ _ k,border_eq _ _ k,mul_right_comm,← mul_assoc,← chi_add,← chi_add]
  congr 2
  unfold jumpCell
  abel

theorem twisted_complement (t : Twist) (u : Cell L H) (i j : Orb (Cell L H)) :
    (1-lower L H t) i j * border t u j =
      border t u i * (1-lower L H t) (shiftCell u i) (shiftCell u j) := by
  rw [Matrix.sub_apply,Matrix.sub_apply,sub_mul,mul_sub,lower,twisted_row]
  simp only [Matrix.one_apply,Equiv.apply_eq_iff_eq]
  by_cases e : i = j <;> simp [e]

theorem translated_ground {t : Twist} {N : ℕ} (hm : L*H = 3*N) (hs : 36 < L*H)
    {u : Cell L H} {T : Op (Orb (Cell L H))} (ht : Implements T (shiftCell u) (border t u))
    {v : Space L H} (hv : v ∈ ground L H t N) : T v ∈ ground L H t N := by
  have h : ZeroMode t N v := hv
  have hn := mem_sector.mp (ht.conserves.sector N v (mem_sector.mpr h.sector))
  have hu : Low t (T v) := by
    intro i
    rw [ht.rows (twisted_complement t u i),h.low,map_zero,smul_zero]
  have hh := (noDouble_iff v).mpr ((third_kernel hm hs h.sector h.low).mpr h.pair)
  have hd : NoDouble (T v) := by
    intro x
    rw [ht.step,map_smul,ht.step,shiftCell_at,shiftCell_at]
    simp only [hh (x+u),map_zero,smul_zero]
  exact ⟨hn,hu,(third_kernel hm hs hn hu).mp ((noDouble_iff _).mp hd)⟩

end FCI.Box
