module

public import FCI.Generators

/-!
# Cubing an alternating form produces a fermionic contact zero mode

The single-particle rows used in the determinant have one third of the
flux. Their cube has the prescribed physical quasiperiods.
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.Box
open _root_.FCI.Frame

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {n L H : ℕ}

abbrev Alt (n : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] :=
  E [⋀^Fin n]→ₗ[ℂ] ℂ

def fixFirst (A : Alt (n+1) E) (x : E) : Alt n E where
  toMultilinearMap := A.toMultilinearMap.curryLeft x
  map_eq_zero_of_eq' v i j he hn := by
    apply A.map_eq_zero_of_eq (Fin.cons x v) (i := i.succ) (j := j.succ)
    · simpa
    · exact (Fin.succ_injective n).ne hn

def evalFirst (A : Alt (n+1) E) (v : Fin n → E) : E →ₗ[ℂ] ℂ where
  toFun x := A (Matrix.vecCons x v)
  map_add' x y := A.map_vecCons_add v x y
  map_smul' c x := A.map_vecCons_smul v c x

def slater (A : Alt n E) (F : ℂ → E) (z : Points n) := A (F ∘ z)

theorem slater_cons (A : Alt (n+1) E) (F : ℂ → E) (x : ℂ) (z : Points n) :
    slater A F (cons x z) = A (Matrix.vecCons (F x) (F ∘ z)) := by
  unfold slater
  congr 1
  funext i
  cases i using Fin.cases <;> simp

theorem slater_tail (A : Alt (n+1) E) (F : ℂ → E) (x : ℂ) (z : Points n) :
    slater A F (cons x z) = slater (fixFirst A (F x)) F z := by
  rw [slater_cons]
  rfl

theorem swap_first (x y : ℂ) (z : Points n) :
    cons y (cons x z) ∘ Equiv.swap (0 : Fin (n+2)) (Fin.succ 0) = cons x (cons y z) := by
  funext i
  cases i using Fin.cases with
  | zero => rw [Function.comp_apply,Equiv.swap_apply_left,cons_succ,cons_zero,cons_zero]
  | succ i =>
    cases i using Fin.cases with
    | zero => rw [Function.comp_apply,Equiv.swap_apply_right,cons_succ,cons_zero,cons_zero]
    | succ i =>
      rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
        ((Fin.succ_injective _).ne (Fin.succ_ne_zero _))]
      simp

theorem slater_swap (A : Alt (n+2) E) (F : ℂ → E) (x y : ℂ) (z : Points n) :
    slater A F (cons x (cons y z)) = -slater A F (cons y (cons x z)) := by
  rw [slater,slater,← swap_first,← Function.comp_assoc]
  exact A.map_swap _ (Fin.succ_ne_zero _).symm

structure ThirdRow (L H : ℕ) (F : ℂ → E) : Prop where
  entire : Differentiable ℂ F
  first : ∀ z, F (z+offset L H (1,0)) =
    Complex.exp (exponent (offset L H (1,0)) z / 3) • F z
  second : ∀ z, F (z+offset L H (0,1)) =
    Complex.exp (exponent (offset L H (0,1)) z / 3) • F z

variable [FiniteDimensional ℂ E] {F : ℂ → E}

theorem slater_diff (hF : Differentiable ℂ F) (A : Alt (n+1) E) (z : Points n) :
    Differentiable ℂ (fun x => slater A F (cons x z)) := by
  simp only [slater_cons]
  exact (evalFirst A (F ∘ z)).toContinuousLinearMap.differentiable.comp hF

theorem cube_section [NeZero L] [NeZero H] (hF : ThirdRow L H F) (A : Alt (n+1) E)
    (z : Points n) : Section L H 0 (fun x => (slater A F (cons x z))^3) := by
  have aux (j : Site) (hj : j.1*j.2 = 0)
      (hr : ∀ z, F (z+offset L H j) = Complex.exp (exponent (offset L H j) z/3) • F z) :
      Rule L H 0 (fun x => (slater A F (cons x z))^3) j := by
    intro x
    dsimp only
    rw [slater_cons,slater_cons,hr,A.map_vecCons_smul,smul_eq_mul,mul_pow,
      ← Complex.exp_nat_mul,primitive_factor L H j hj]
    rw [show (↑(3:ℕ):ℂ)*(exponent (offset L H j) x/3) = exponent (offset L H j) x by push_cast; ring]
  exact generated_rule ((slater_diff hF.entire A z).pow 3)
    (aux (1,0) (by decide) hF.first) (aux (0,1) (by decide) hF.second)

theorem cube_admissible [NeZero L] [NeZero H] (hF : ThirdRow L H F) (A : Alt n E) :
    Compatible L H 0 n (fun z => (slater A F z)^3) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [Compatible]
    refine ⟨cube_section hF A,?_,?_⟩
    · cases n with
      | zero => trivial
      | succ n =>
        rw [Skew]
        intro x y w
        rw [slater_swap]
        ring
    · intro x
      simp only [slater_tail]
      exact ih _

theorem cube_diagonal (hF : Differentiable ℂ F) (A : Alt n E) :
    Diagonal n (fun z => (slater A F z)^3) := by
  match n with
  | 0 => trivial
  | 1 => trivial
  | n+2 =>
    rw [Diagonal]
    intro z w
    have h0 : slater A F (cons z (cons z w)) = 0 := by
      have he := slater_swap A F z z w
      exact (mul_eq_zero.mp (show (2:ℂ)*slater A F (cons z (cons z w)) = 0 by
        rw [two_mul,← neg_eq_iff_add_eq_zero];exact he.symm)).resolve_left (by norm_num)
    have he := ((slater_diff hF A (cons z w) z).hasDerivAt.pow 3).deriv
    simpa [h0] using! he

end FCI.Box
