module

public import FCI.Bose.Lattice
public import FCI.Rank

/-!
# Quasiperiodicity at area π, expressed in the doubled cell
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose
open Fock

open _root_.FCI.Frame
variable {L H : ℕ} {x y : ℝ} {z w u : ℂ} {i j : Site} {α β : Fin 2}

def multiplier (x y : ℝ) (s : Site) (w : ℂ) :=
  phase x y s * Complex.exp ((conj (pos s)*w+((‖pos s‖^2:ℝ):ℂ)/2)/2)

theorem translate_atom (β : Fin 2) (x y : ℝ) (s i : Site) (w : ℂ) :
    atom β x y (s+i) (w+pos s) = multiplier x y s w * atom β x y i w := by
  have hh : ((conj (Z s)*Z i).im:ℂ)*Complex.I + expo (pos s + pos i) (w + pos s)/2 =
      (conj (pos s)*w+((‖pos s‖^2:ℝ):ℂ)/2)/2 + expo (pos i) w/2 := by
    have he := translate_expo (pos s) (pos i) w
    rw [wide_area] at he
    push_cast at he ⊢
    linear_combination he/2
  unfold atom blochTerm multiplier gaussian
  rw [phase_add,pos_add,show w+pos s-(pos s+pos i) = w-pos i by ring,
    mul_assoc (phase x y s * phase x y i) (Complex.exp _) (Complex.exp _),← Complex.exp_add,hh,Complex.exp_add]
  ring

theorem translate_periodize (β : Fin 2) (x y : ℝ) (s : Site) (w : ℂ) :
    periodize β x y (w+pos s) = multiplier x y s w * periodize β x y w := by
  unfold periodize
  rw [← (Equiv.addLeft s).tsum_eq,← tsum_mul_left]
  apply tsum_congr
  exact fun i => translate_atom β x y s i w

theorem norm_multiplier (x y : ℝ) (s : Site) (w : ℂ) :
    ‖multiplier x y s w‖ = exp (‖w+pos s‖^2/4-‖w‖^2/4) := by
  rw [multiplier,norm_mul,phase_norm,one_mul,Complex.norm_exp,Complex.div_ofNat_re]
  congr 1
  simp only [Complex.add_re,Complex.div_ofNat_re,Complex.ofReal_re,Complex.mul_re,
    Complex.conj_re,Complex.conj_im,Complex.sq_norm,Complex.normSq_apply,Complex.add_im]
  ring

theorem pos_turn (L H : ℕ) (s : Site) :
    pos (turn L H s) = Z (turn (2*L) H s) := by
  unfold pos
  congr 1
  simp [turn,wide]
  ring

end FCI.Bose
