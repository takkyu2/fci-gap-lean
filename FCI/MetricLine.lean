module

public import FCI.MetricGap
public import FCI.RootBudget

/-!
# Localized coordinates for the isometric endpoint and the intervening metrics
-/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open Fock _root_.FCI.Frame Jets Harmonic

variable {L H : ℕ}

def multiplierValue (t : Deformation) (k : Twist) : ℝ :=
  match t.weight with
  | none => damping k
  | some a => a.val k

theorem atten_eq (t : Deformation) (p : Index L H) :
    atten t p = multiplierValue t (momentum t p.1) := by
  rcases t with ⟨t,_|u⟩ <;> rfl

def mShape (t : Deformation) (i : Fin 2) (w : ℂ) (k : Twist) :=
  (multiplierValue t k:ℂ) * (frameRad k:ℂ)⁻¹ * (c i:ℂ) * theta i k.1 k.2 w

def mLocal (t : Deformation) (x : Cell L H) (p : Index L H) (w : ℂ) :=
  entry t (mShape t p.2 w) x p.1

theorem mLocal_diff (t : Deformation) (x : Cell L H) (p : Index L H) :
    Differentiable ℂ (mLocal t x p) := by
  unfold mLocal entry mShape
  apply Differentiable.const_mul
  apply Differentiable.fun_sum
  intro k _
  exact ((entire _ _ _).const_mul _).const_mul _

theorem mLocal_move [NeZero L] [NeZero H] (t : Deformation) (x : Cell L H)
    (p : Index L H) (s : Site) (w : ℂ) :
    mLocal t x p (w+Z s) = bridge t x s w * mLocal t (land x s) p w := by
  unfold mLocal entry mShape
  simp only [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have ht : chi t k (-loc x + loc p.1) * chi t k (-s) =
      chi t k (seam x s) * chi t k (-loc (land x s) + loc p.1) := by
    rw [← chi_add,← chi_add]
    congr 1
    unfold seam
    abel
  rw [translate_theta,multiplier,momentum,chi_phase,bridge,exponent,seam_phase t x k s]
  linear_combination ((scale L H:ℂ)^2 *
    (multiplierValue t (freq t.angle.1 k.1, freq t.angle.2 k.2):ℂ) * (frameRad (freq t.angle.1 k.1, freq t.angle.2 k.2):ℂ)⁻¹ * (c p.2:ℂ) *
    (parity s:ℂ) * Complex.exp (conj (Z s)*w + ((‖Z s‖^2:ℝ):ℂ)/2) *
    theta p.2 (freq t.angle.1 k.1) (freq t.angle.2 k.2) w) * ht

theorem mLocal_origin [NeZero L] [NeZero H] (t : Deformation) (p : Index L H) :
    mLocal t 0 p = mRow t p := by
  funext w
  rw [mRow_decomp,Fintype.sum_prod_type]
  simp only [packet_coeff,mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true]
  rw [mLocal,entry,show loc (0 : Cell L H) = 0 by simp [loc],mul_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [mShape,basisRow,atten_eq,momentum,neg_zero,zero_add]
  ring

end FCI.Box
