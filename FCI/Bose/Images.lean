module

public import FCI.Bose.Lift

/-!
# Identifying the zero-mode space with symmetric sections vanishing at collisions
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

theorem wave_dark (hn : Sector n ψ) (hl : Low (plane L H θ) ψ)
    (hc : Compatible L H θ n (wave L H θ n ψ)) : Dark θ n ψ := by
  refine ⟨hl,hn,fun z => ?_⟩
  have hz (φ : Space L H) (h : Sector 0 φ) : probe L H θ z φ = 0 := by
    simp only [probe,row_apply,take_none h,smul_zero,sum_const_zero]
  match n with
  | 0 => rw [diagonalPair,hz _ hn,map_zero]
  | 1 => exact hz _ (take_sector hn _)
  | n+2 =>
    rw [Compatible,Exclusion] at hc
    have h' : Sector n (diagonalPair θ ψ z) := take_sector (take_sector hn _) _
    apply wave_injective ((hl.row _).row _) h'
    funext w
    change wave L H θ n (probe L H θ z (probe L H θ z ψ)) w = 0
    rw [← wave_cons,← wave_cons]
    exact hc.2.1.2 z w

theorem Dark.admissible (h : Dark θ n ψ) : Compatible L H θ n (wave L H θ n ψ) := by
  induction n generalizing ψ with
  | zero => trivial
  | succ n ih =>
    rw [Compatible]
    refine ⟨wave_sheet θ ψ,?_,fun x => ?_⟩
    · cases n with
      | zero => trivial
      | succ n =>
        rw [Exclusion]
        constructor
        · intro x y w
          simp only [wave_cons]
          rw [probe,probe,row_comm]
        intro x w
        rw [wave_cons,wave_cons,← diagonalPair,h.pair,map_zero,Pi.zero_apply]
    · simp only [wave_cons]
      exact ih (h.remove x)

def images (L H : ℕ) (θ : Twist) (n : ℕ) : Submodule ℂ (Points n → ℂ) :=
  (ground L H θ n).map (wave L H θ n)

theorem in_images [NeZero L] [NeZero H] {f : Points n → ℂ}
    (hf : Compatible L H θ n f) : f ∈ images L H θ n := by
  obtain ⟨ψ,hn,hl,rfl⟩ := represent hf
  exact ⟨ψ, wave_dark hn hl hf,rfl⟩

theorem images_finrank (L H : ℕ) (θ : Twist) (n : ℕ) :
    Module.finrank ℂ (images L H θ n) = Module.finrank ℂ (ground L H θ n) := by
  rw [images, ← LinearMap.range_domRestrict]
  apply LinearMap.finrank_range_of_inj
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro ψ he
  have h : Dark θ n ψ.val := ψ.property
  exact Subtype.ext (wave_injective h.low h.sector he)

theorem images_iff [NeZero L] [NeZero H] {f : Points n → ℂ} :
    f ∈ images L H θ n ↔ Compatible L H θ n f := by
  refine ⟨?_, in_images⟩
  rintro ⟨ψ,hψ,rfl⟩
  exact Dark.admissible hψ

end FCI.Bose
