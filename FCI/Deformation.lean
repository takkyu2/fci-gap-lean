module

public import FCI.Images
public import FCI.PairSquare

/-!
# Uniform Fourier multipliers between the physical and isometric inner products
-/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open Fock _root_.FCI.Frame Jets

variable {L H : ℕ}

/-- No smoothness or Fourier decay is needed for the square estimate. -/
structure Multiplier where
  val : Twist → ℝ
  range : ∀ k, 912/1000 ≤ val k ^ 2 ∧ val k ^ 2 ≤ 1

structure Deformation where
  angle : Twist
  weight : Option Multiplier

instance : Coe Deformation Twist := ⟨Deformation.angle⟩

def original (t : Twist) : Deformation := ⟨t, none⟩

def isometryData (t : Twist) : Deformation :=
  ⟨t,some ⟨fun _ => 1, fun _ => by norm_num⟩⟩

def atten (t : Deformation) (p : Orb (Cell L H)) : ℝ :=
  match t.weight with
  | none => shrink t p
  | some d => d.val (momentum t p.1)

theorem atten_sq (t : Deformation) (p : Orb (Cell L H)) :
    912/1000 ≤ atten t p ^ 2 ∧ atten t p ^ 2 ≤ 1 := by
  unfold atten
  split
  · exact shrink_sq t p
  · exact Multiplier.range _ _

def mRow (t : Deformation) (p : Orb (Cell L H)) (z : ℂ) : ℂ :=
  match t.weight with
  | none => row t p z
  | some _ => ∑ i, (atten t i : ℂ) * basisRow t i z * packet t i p

theorem mRow_decomp (t : Deformation) (p : Orb (Cell L H)) (z : ℂ) :
    mRow t p z = ∑ i, (atten t i : ℂ) * basisRow t i z * packet t i p := by
  rcases t with ⟨t,_|d⟩
  · exact row_decomp t p z
  · rfl

theorem mRow_diff (t : Deformation) (p : Orb (Cell L H)) :
    Differentiable ℂ (mRow t p) := by
  rw [funext (mRow_decomp t p)]
  exact Differentiable.fun_sum fun i _ => ((basis_diff t i).const_mul _).mul_const _

theorem m_period (t : Deformation) (p : Orb (Cell L H)) (j : Site) (w : ℂ) :
    mRow t p (w+Z (turn L H j)) = twistFactor t L H j w * mRow t p w := by
  rw [mRow_decomp,mRow_decomp,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have h := (basis_section t i).rule w j
  rw [show basisRow t i (w + Z (turn L H j)) = _ from h]
  ring

end FCI.Box
