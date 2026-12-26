module

public import FCI.Creation

/-!
# Solving the first contraction equations

Dual creation times evaluation, summed over the interpolation points, is
the particle number on the lower band. This permits a recursive lift of
antisymmetric functions and does not require orthogonal evaluation rows.
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.Fock
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} {ψ φ : State ι}

theorem Sector.sub (h : Sector n ψ) (h' : Sector n φ) : Sector n (ψ-φ) := by
  intro s hs
  by_cases hv : ψ s = 0
  · exact h' s (by simpa [hv] using hs)
  · exact h s hv

end FCI.Fock

namespace FCI.Box
open Fock Jets
variable {L H n : ℕ} {θ : Twist} {ψ φ : State (Orb (Cell L H))}

theorem Low.sub (h : Low θ ψ) (h' : Low θ φ) : Low θ (ψ-φ) := by
  intro i
  rw [map_sub, h i, h' i, sub_self]

namespace Chart

variable (U : Chart L H θ)
variable {F : Cell L H → State (Orb (Cell L H))}

def build (F : Cell L H → State (Orb (Cell L H))) := ∑ j, U.add j (F j)

theorem build_sector (h : ∀ j, Sector n (F j)) : Sector (n+1) (U.build F) :=
  Sector.sum fun j => (h j).put _

theorem build_low (h : ∀ j, Low θ (F j)) : Low θ (U.build F) :=
  Low.sum fun j => U.add_low (h j) j

theorem extract (F : Cell L H → State (Orb (Cell L H))) (i : Cell L H) :
    U.take i (U.build F) + (∑ j, U.add j (U.take i (F j))) = F i := by
  rw [build,map_sum,← sum_add_distrib]
  simp [U.car]

def count (ψ : State (Orb (Cell L H))) := U.build fun j => U.take j ψ

theorem take_count (ψ : State (Orb (Cell L H))) (i : Cell L H) :
    U.take i (U.count ψ) = U.take i ψ + U.count (U.take i ψ) := by
  have hh (j : Cell L H) : U.take i (U.take j ψ) = -U.take j (U.take i ψ) := mode_mode _ _ _
  have he := U.extract (fun j => U.take j ψ) i
  simp only [hh,map_neg,sum_neg_distrib,← sub_eq_add_neg] at he
  exact sub_eq_iff_eq_add.mp he

theorem count_eq (hs : Sector n ψ) (hl : Low θ ψ) : U.count ψ = (n:ℂ) • ψ := by
  induction n generalizing ψ with
  | zero =>
    have hh (i) : U.take i ψ = 0 := hs.empty _
    simp [count,build,hh]
  | succ n ih =>
    have hL : Low θ (U.count ψ) := U.build_low (fun i => hl.jet _ 0)
    have hN : Sector (n+1) (U.count ψ) := U.build_sector (fun i => hs.mode _)
    apply sub_eq_zero.mp
    apply U.separate (hL.sub (hl.smul _)) (hN.sub (hs.smul _))
    intro i
    rw [map_sub,map_smul,take_count,ih (ψ := U.take i ψ) (hs.mode _) (hl.mode _),Nat.cast_succ,add_smul,
      one_smul,add_comm,sub_self]

theorem solve (hn : ∀ j, Sector n (F j)) (hl : ∀ j, Low θ (F j))
    (ha : ∀ i j, U.take i (F j) = -U.take j (F i)) :
    ∃ ψ, Sector (n+1) ψ ∧ Low θ ψ ∧ ∀ i, U.take i ψ = F i := by
  let c := (n:ℂ)+1
  have hc : c ≠ 0 := by
    unfold c
    exact_mod_cast (show n+1 ≠ 0 by omega)
  refine ⟨c⁻¹ • U.build F,(U.build_sector hn).smul _,(U.build_low hl).smul _,fun i => ?_⟩
  have he := U.extract F i
  have ht (j) : U.add j (U.take i (F j)) = -U.add j (U.take j (F i)) := by
    rw [ha, map_neg]
  simp only [ht,sum_neg_distrib, ← sub_eq_add_neg] at he
  have he' : U.take i (U.build F) - U.count (F i) = F i := he
  rw [U.count_eq (hn i) (hl i)] at he'
  rw [map_smul, sub_eq_iff_eq_add.mp he',add_comm]
  have h : (n:ℂ) • F i + F i = c • F i := by simp [c,add_smul]
  rw [h,inv_smul_smul₀ hc]

end Chart
end FCI.Box
