module

public import FCI.Bose.Exclusion

/-!
# A lift from symmetric sections to the physical hard-core spin space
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

variable {F : Orb (Cell L H) → Space L H} {f : Points (n+1) → ℂ}

theorem sample_rows (hw : ∀ i z, wave L H θ n (Bose.lower i ψ) z =
    values L H (fun x => f (Box.cons x z)) i) (v : Orb (Cell L H) → ℂ) (z : Points n) :
    wave L H θ n (Bose.row v ψ) z =
      v ⬝ᵥ values L H (fun x => f (Box.cons x z)) := by
  simp only [row_apply,map_sum, map_smul,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,hw,dotProduct]

variable [NeZero L] [NeZero H]

theorem lifted (hf : Compatible L H θ (n+1) f) (hn : Sector (n+1) ψ)
    (hl : ∀ i, Low (plane L H θ) (Bose.lower i ψ))
    (hw : ∀ i z, wave L H θ n (Bose.lower i ψ) z = values L H (fun x => f (Box.cons x z)) i) :
    Low (plane L H θ) ψ ∧ wave L H θ (n+1) ψ = f := by
  rw [Compatible] at hf
  constructor
  · intro i
    have hr : Low (plane L H θ) (Bose.row ((1-plane L H θ) i) ψ) := by
      rw [row_apply]
      exact Low.sum (fun j => (hl j).smul _)
    apply wave_injective hr (take_sector hn _)
    funext z
    rw [sample_rows hw,Pi.zero_apply]
    have h := ((hf.1 z).interpolate).2
    have he : (1-plane L H θ) *ᵥ values L H (fun x => f (Box.cons x z)) = 0 := by
      rw [Matrix.sub_mulVec,Matrix.one_mulVec,h,sub_self]
    exact congrFun he i
  funext z
  have h := congrFun ((hf.1 (Fin.tail z)).interpolate).1 (z 0)
  conv_lhs => rw [← decompose z, wave_cons]
  rw [probe,sample_rows hw]
  rw [decompose] at h
  exact h

theorem represent {g : Points n → ℂ} (hf : Compatible L H θ n g) :
    ∃ ψ, Sector n ψ ∧ Low (plane L H θ) ψ ∧ wave L H θ n ψ = g := by
  induction n with
  | zero =>
    let u := vacuum (Orb (Cell L H))
    have h : Sector 0 u := vacuum_sector _
    refine ⟨g 0 • u,h.smul _,fun i => ?_,?_⟩
    · simp only [row_apply,take_none (h.smul _),smul_zero,sum_const_zero]
    funext z
    have hz : z = 0 := Subsingleton.elim _ _
    rw [hz,wave_zero]
    simp [u,vacuum]
  | succ n ih =>
    have h := hf
    rw [Compatible] at h
    choose V hv hot hw using fun i : Orb (Cell L H) => ih (h.2.2 (tile i))
    let F := fun i : Orb (Cell L H) => (scalar (loc i.1) i.2)⁻¹ • V i
    have hn (i) : Sector n (F i) := (hv i).smul _
    have hl (i) : Low (plane L H θ) (F i) := (hot i).smul _
    have hx (i) (z : Points n) :
        wave L H θ n (F i) z = values L H (fun x => g (Box.cons x z)) i := by
      simp only [F,map_smul,Pi.smul_apply,smul_eq_mul,hw,values,div_eq_inv_mul]
    obtain ⟨h1,h2⟩ := exclusion_removal h.2.1 hn hl hx
    have hr := assemble_lower hn h1 h2
    exact ⟨assemble n F,assemble_sector hn,lifted hf (assemble_sector hn)
      (fun i => by rw [hr]; exact hl i) (fun i z => by rw [hr]; exact hx i z)⟩

end FCI.Bose
