module

public import FCI.Bose.Overlap

/-!
# Only even vertical frequencies contribute to the trace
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

def tall (i : Site) : Site := (i.1,2*i.2)

theorem tall_inj : Function.Injective tall := by
  rintro ⟨x,y⟩ ⟨s,t⟩ he
  simp [tall] at he
  exact Prod.ext he.1 he.2

theorem diagonal (x y : ℝ) (i : Site) :
    entry 0 0 x y i + entry 1 1 x y i =
      Frame.phase x y i * Complex.exp (-((‖pos i‖^2:ℝ):ℂ)/4) *
        (1 + (-1:ℂ)^i.2) / 2 := by
  simp only [entry,overlap_diag,subsite_phase,Fin.val_zero,Fin.val_one,
    Nat.cast_zero,Nat.cast_one,zero_mul,mul_zero,one_mul,Complex.ofReal_zero,
    neg_zero,Complex.exp_zero,parity_phase]
  ring

theorem odd_cancel (x y : ℝ) (i : Site) (hi : i ∉ Set.range tall) :
    entry 0 0 x y i + entry 1 1 x y i = 0 := by
  have hn : ¬Even i.2 := by
    rintro ⟨j,hj⟩
    exact hi ⟨(i.1,j),Prod.ext rfl (by simp [tall,two_mul,hj])⟩
  rw [diagonal,neg_one_zpow_eq_ite]
  simp [hn]

def traceTerm (x y : ℝ) (z : Site) := Frame.phase x y (tall z) * ((q^(m z):ℝ):ℂ)^2

theorem even_entry (x y : ℝ) (i : Site) :
    entry 0 0 x y (tall i) + entry 1 1 x y (tall i) = traceTerm x y i := by
  have he : Even (tall i).2 := ⟨i.2,two_mul _⟩
  have hz : pos (tall i) = Z i + Z i := by
    rw [pos,← Z_add]
    simp [tall,wide,two_mul]
    rfl
  have hx : ‖pos (tall i)‖^2 = 4*‖Z i‖^2 := by
    rw [hz,← two_mul,norm_mul,Complex.norm_ofNat]
    ring
  rw [diagonal,he.neg_one_zpow,traceTerm,← decay,hx,Complex.ofReal_exp,
    sq (Complex.exp _),← Complex.exp_add]
  push_cast
  ring_nf

theorem trace_sum (x y : ℝ) :
    HasSum (traceTerm x y) (gram x y).trace := by
  have h : HasSum (fun z => entry 0 0 x y z + entry 1 1 x y z) (gram x y).trace := by
    rw [Matrix.trace,Fin.sum_univ_two]
    exact (gram_sum 0 0 x y).add (gram_sum 1 1 x y)
  simpa only [Function.comp_def,even_entry] using
    (tall_inj.hasSum_iff (fun z hz => odd_cancel x y z hz)).mpr h

end FCI.Bose
