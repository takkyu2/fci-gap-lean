module

public import FCI.Bose.Generators
public import FCI.Slater

/-!
# Squaring a determinant produces a symmetric section vanishing on every diagonal
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose
open Fock
open _root_.FCI.Frame Box
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {n L H : ℕ}

structure QuarterRow (L H : ℕ) (F : ℂ → E) : Prop where
  entire : Differentiable ℂ F
  first : ∀ z, F (z+offset L H (1,0)) =
    Complex.exp (exponent (offset L H (1,0)) z / 4) • F z
  second : ∀ z, F (z+offset L H (0,1)) =
    Complex.exp (exponent (offset L H (0,1)) z / 4) • F z

variable [FiniteDimensional ℂ E] {F : ℂ → E}

theorem square_section [NeZero L] [NeZero H] (hF : QuarterRow (2*L) H F) (A : Alt (n+1) E)
    (z : Points n) : Sheet L H 0 (fun x => (slater A F (Box.cons x z))^2) := by
  have aux (j : Site) (hj : j.1*j.2 = 0)
      (hr : ∀ z, F (z+offset (2*L) H j) = Complex.exp (exponent (offset (2*L) H j) z/4) • F z) :
      Rule L H 0 (fun x => (slater A F (Box.cons x z))^2) j := by
    intro x
    dsimp only
    rw [slater_cons,slater_cons,hr,A.map_vecCons_smul,smul_eq_mul,mul_pow,
      ← Complex.exp_nat_mul,primitive_factor L H j hj]
    rw [show (↑(2:ℕ):ℂ)*(exponent (offset (2*L) H j) x/4) = exponent (offset (2*L) H j) x / 2 by push_cast; ring]
  exact generated_rule ((slater_diff hF.entire A z).pow 2)
    (aux (1,0) (by decide) hF.first) (aux (0,1) (by decide) hF.second)

theorem square_admissible [NeZero L] [NeZero H] (hF : QuarterRow (2*L) H F) (A : Alt n E) :
    Compatible L H 0 n (fun z => (slater A F z)^2) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [Compatible]
    refine ⟨square_section hF A,?_,?_⟩
    · cases n with
      | zero => trivial
      | succ n =>
        rw [Exclusion]
        constructor
        · intro x y w
          rw [slater_swap,neg_sq]
        intro x w
        have hz := slater_swap A F x x w
        have he : slater A F (Box.cons x (Box.cons x w)) = 0 := by
          linear_combination hz / 2
        rw [he,zero_pow (by decide)]
    · intro x
      simp only [slater_tail]
      exact ih _


end FCI.Bose
