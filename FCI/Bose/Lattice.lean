module

public import FCI.Degree
public import FCI.Period

/-!
# The half-density Bargmann coordinate and the magnetic cell phase
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose
open Fock

open _root_.FCI.Frame
variable {L H : ℕ} {x y : ℝ} {z w u : ℂ} {i j : Site} {α β : Fin 2}

theorem wide_inj : Function.Injective wide := by
  rintro ⟨x,y⟩ ⟨s,t⟩ he
  simp [wide] at he
  exact Prod.ext he.1 he.2

theorem locate_inj (α : Fin 2) : Function.Injective (fun s : Site => wide s + point α) :=
  fun _ _ he => wide_inj (add_right_cancel he)

theorem pos_add (i j : Site) : pos (i+j) = pos i + pos j := by rw [pos,map_add,Z_add]; rfl
@[simp] theorem pos_zero : pos 0 = 0 := by simp [pos]
@[simp] theorem pos_neg (i : Site) : pos (-i) = -pos i := by simp [pos]

theorem wide_area (i j : Site) : (conj (pos i)*pos j).im = 2*(conj (Z i)*Z j).im := by
  rw [pos,pos,symplectic,symplectic]
  simp [wide,wedge]
  ring

theorem gaussian_norm (u w : ℂ) :
    ‖gaussian u w‖ = exp (‖w‖^2/4-‖w-u‖^2/4) := by
  rw [gaussian,Complex.norm_exp,Complex.div_ofNat_re]
  congr 1
  simp only [expo,Complex.sub_re,Complex.div_ofNat_re,Complex.ofReal_re,
    Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.sq_norm,
    Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  ring

theorem atom_norm (β : Fin 2) (x y : ℝ) (i : Site) (w : ℂ) :
    ‖atom β x y i w‖ = exp (‖w‖^2/4-‖w-Z (wide i + point β)‖^2/4) := by
  rw [atom,blochTerm,norm_mul,norm_mul,phase_norm,one_mul,gaussian_norm,
    gaussian_norm,← exp_add,sub_add_sub_cancel,Z_add,sub_add_eq_sub_sub]
  rfl

end FCI.Bose
