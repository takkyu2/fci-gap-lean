module

public import FCI.Bose.Images
public import FCI.Weyl

/-!
# Displacements of the auxiliary coordinates at half the Gaussian exponent
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose
open Fock

open _root_.FCI.Frame
variable {L H : ℕ} {x y : ℝ} {z w u : ℂ} {i j : Site} {α β : Fin 2}

open Matrix

open Box
variable {N n : ℕ} {θ : Twist} {ψ : Space L H} {p : Orb (Cell L H)}

variable {f : ℂ → ℂ}

def displacer (u z : ℂ) := Complex.exp ((-(conj u)*z - ((‖u‖^2:ℝ):ℂ)/2)/2)

def slideHalf (u : ℂ) (f : ℂ → ℂ) (z : ℂ) := displacer u z * f (z+u)

theorem displacer_diff (u : ℂ) : Differentiable ℂ (displacer u) := by
  unfold displacer; fun_prop

theorem slideHalf_diff (hf : Differentiable ℂ f) (u : ℂ) : Differentiable ℂ (slideHalf u f) :=
  (displacer_diff u).mul (hf.comp (differentiable_id.add_const u))

theorem slideHalf_ne {u : ℂ} (hn : f ≠ 0) : slideHalf u f ≠ 0 := by
  intro he
  apply hn
  funext z
  have h := congrFun he (z-u)
  rw [slideHalf, sub_add_cancel, Pi.zero_apply] at h
  exact (mul_eq_zero.mp h).resolve_left (Complex.exp_ne_zero _)

theorem slideHalf_rule (hf : Sheet L H θ f) (u z : ℂ) (j : Site) :
    slideHalf u f (z+offset (2*L) H j) =
    Complex.exp (skew (offset (2*L) H j) u/2) *
      seam θ L H j z * slideHalf u f z := by
  rw [slideHalf,add_right_comm z, hf.rule, slideHalf, displacer, displacer, seam,
    seam, skew, offset, pos_turn]
  have aux (A x y p q r b : ℂ) (he : x+y = p+q+r) :
      Complex.exp x * (A * Complex.exp y * b) =
      Complex.exp p * (A * Complex.exp q) * (Complex.exp r * b) := by
    have e : Complex.exp x * Complex.exp y = Complex.exp p * Complex.exp q * Complex.exp r := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, he]
    linear_combination A*b*e
  apply aux
  ring

def halfPhase (u v : ℂ) := Complex.exp ((((conj u*v).im:ℂ)*Complex.I)/2)

theorem amp_product (u v z : ℂ) :
    displacer u z * displacer v (z+u) = halfPhase u v * displacer (u+v) z := by
  rw [displacer,displacer,halfPhase,displacer,← Complex.exp_add,← Complex.exp_add,
    Complex.sq_norm (u+v), Complex.normSq_add, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq,map_add]
  push_cast
  congr 1
  linear_combination -1/2 * re_correction u v

theorem phase_ne (u v : ℂ) : halfPhase u v ≠ 0 := Complex.exp_ne_zero _

def transport (n : ℕ) (u : ℂ) : Module.End ℂ (Points n → ℂ) where
  toFun f z := (∏ i, displacer u (z i)) * f (fun i => z i+u)
  map_add' f g := by ext z; simp [mul_add]
  map_smul' a f := by ext z; simp [mul_left_comm]

theorem transport_apply (f : Points n → ℂ) (u : ℂ) (z : Points n) :
    transport n u f z = (∏ i, displacer u (z i)) * f (fun i => z i+u) := rfl

theorem transport_mul (n : ℕ) (u v : ℂ) :
    transport n u * transport n v = halfPhase u v ^ n • transport n (u+v) := by
  apply LinearMap.ext
  intro f
  funext z
  simp only [mul_apply_eq_comp,transport_apply,LinearMap.smul_apply, Pi.smul_apply,smul_eq_mul]
  rw [← mul_assoc, ← prod_mul_distrib]
  simp only [amp_product,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,mul_assoc,add_assoc]

theorem transport_zero (n : ℕ) : transport n 0 = 1 := by
  apply LinearMap.ext
  intro f
  funext z
  simp [transport_apply,displacer]

theorem transport_injective (n : ℕ) (u : ℂ) : Function.Injective (transport n u) := by
  intro f g he
  have hh : (transport n (-u)*transport n u) f = (transport n (-u)*transport n u) g := congrArg (transport n (-u)) he
  rw [transport_mul, neg_add_cancel,transport_zero,LinearMap.smul_apply,LinearMap.smul_apply,
    one_apply_eq_self,one_apply_eq_self] at hh
  exact smul_right_injective _ (pow_ne_zero _ (phase_ne _ _)) hh

theorem transport_cons (f : Points (n+1) → ℂ) (u x : ℂ) (z : Points n) :
    transport (n+1) u f (Box.cons x z) =
      displacer u x * transport n u (fun w => f (Box.cons (x+u) w)) z := by
  have he : (fun i => Box.cons x z i + u) = Box.cons (x+u) (fun i => z i + u) := by
    funext i
    cases i using Fin.cases <;> simp
  rw [transport_apply,he,transport_apply,Fin.prod_univ_succ]
  simp [mul_assoc]


end FCI.Bose
