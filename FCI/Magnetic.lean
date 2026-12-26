module

public import FCI.ContactWave

/-!
# Magnetic translation of a many-particle wave function

These translations act on the auxiliary coordinates only. The physical
lattice has no applied magnetic field. We track the phase in a fixed
trivialization of the scalar sections.
-/

@[expose] public section
noncomputable section
open Finset Real
open scoped ComplexConjugate
namespace FCI.Box
open _root_.FCI.Frame Fock Jets

variable {L H n : ℕ} {θ : Twist} {ψ : State (Orb (Cell L H))}

theorem wave_admissible (θ : Twist) (ψ : State (Orb (Cell L H))) (n : ℕ) :
    Compatible L H θ n (wave L H θ n ψ) := by
  induction n generalizing ψ with
  | zero => trivial
  | succ n ih =>
    rw [Compatible]
    refine ⟨wave_section θ ψ,?_,?_⟩
    · cases n with
      | zero => trivial
      | succ n =>
        rw [Skew]
        intro x y w
        have he : oneRow θ (oneRow θ ψ x) y = -oneRow θ (oneRow θ ψ y) x := mode_mode _ _ _
        simp only [wave_cons]
        rw [he,map_neg,Pi.neg_apply]
    · intro x
      simp only [wave_cons]
      exact ih _

theorem wave_diagonal (h : ZeroMode θ n ψ) : Diagonal n (wave L H θ n ψ) := by
  match n with
  | 0 => trivial
  | 1 => trivial
  | n+2 =>
    rw [Diagonal]
    intro z w
    rw [wave_pair,h.pair,map_zero,Pi.zero_apply]

theorem images_iff [NeZero L] [NeZero H] {f : Points n → ℂ} :
    f ∈ images L H θ n ↔ Compatible L H θ n f ∧ Diagonal n f := by
  refine ⟨?_, fun h => in_images h.1 h.2⟩
  rintro ⟨ψ,hψ,rfl⟩
  exact ⟨wave_admissible θ ψ n,wave_diagonal hψ⟩

def areaPhase (u v : ℂ) := Complex.exp (((conj u*v).im:ℂ)*Complex.I)

theorem amp_product (u v z : ℂ) :
    shiftAmp u z * shiftAmp v (z+u) = areaPhase u v * shiftAmp (u+v) z := by
  rw [shiftAmp,shiftAmp,areaPhase,shiftAmp,← Complex.exp_add,← Complex.exp_add,
    Complex.sq_norm (u+v), Complex.normSq_add, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq,map_add]
  push_cast
  congr 1
  linear_combination -re_correction u v

theorem phase_ne (u v : ℂ) : areaPhase u v ≠ 0 := Complex.exp_ne_zero _

def move (n : ℕ) (u : ℂ) : Module.End ℂ (Points n → ℂ) where
  toFun f z := (∏ i, shiftAmp u (z i)) * f (fun i => z i+u)
  map_add' f g := by ext z; simp [mul_add]
  map_smul' a f := by ext z; simp [mul_left_comm]

theorem move_apply (f : Points n → ℂ) (u : ℂ) (z : Points n) :
    move n u f z = (∏ i, shiftAmp u (z i)) * f (fun i => z i+u) := rfl

theorem move_mul (n : ℕ) (u v : ℂ) :
    move n u * move n v = areaPhase u v ^ n • move n (u+v) := by
  apply LinearMap.ext
  intro f
  funext z
  simp only [mul_apply_eq_comp,move_apply,LinearMap.smul_apply, Pi.smul_apply,smul_eq_mul]
  rw [← mul_assoc, ← prod_mul_distrib]
  simp only [amp_product,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,mul_assoc,add_assoc]

theorem move_zero (n : ℕ) : move n 0 = 1 := by
  apply LinearMap.ext
  intro f
  funext z
  simp [move_apply,shiftAmp]

theorem move_injective (n : ℕ) (u : ℂ) : Function.Injective (move n u) := by
  intro f g he
  have hh : (move n (-u)*move n u) f = (move n (-u)*move n u) g := congrArg (move n (-u)) he
  rw [move_mul, neg_add_cancel,move_zero,LinearMap.smul_apply,LinearMap.smul_apply,
    one_apply_eq_self,one_apply_eq_self] at hh
  exact smul_right_injective _ (pow_ne_zero _ (phase_ne _ _)) hh

theorem move_cons (f : Points (n+1) → ℂ) (u x : ℂ) (z : Points n) :
    move (n+1) u f (cons x z) =
      shiftAmp u x * move n u (fun w => f (cons (x+u) w)) z := by
  have he : (fun i => cons x z i + u) = cons (x+u) (fun i => z i + u) := by
    funext i
    cases i using Fin.cases <;> simp
  rw [move_apply,he,move_apply,Fin.prod_univ_succ]
  simp [mul_assoc]

end FCI.Box
