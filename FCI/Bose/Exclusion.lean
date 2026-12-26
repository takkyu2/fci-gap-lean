module

public import FCI.Bose.Assemble
public import FCI.Bose.Interpolation
public import FCI.Bose.Wave
public import FCI.Build

/-!
# Symmetric sections with vanishing diagonal give consistent removal data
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


def Exclusion : (n : ℕ) → (Points (n+1) → ℂ) → Prop
  | 0, _ => True
  | n+1, g => (∀ x y (w : Points n), g (Box.cons x (Box.cons y w)) =
      g (Box.cons y (Box.cons x w))) ∧ ∀ x (w : Points n), g (Box.cons x (Box.cons x w)) = 0

def Compatible (L H : ℕ) (θ : Twist) : (n : ℕ) → (Points n → ℂ) → Prop
  | 0, _ => True
  | n+1, g => (∀ z, Sheet L H θ (fun x => g (Box.cons x z))) ∧ Exclusion n g ∧
      ∀ x, Compatible L H θ n (fun z => g (Box.cons x z))

theorem wave_site (h : Low (plane L H θ) ψ) (p : Orb (Cell L H)) (z : Points n) :
    wave L H θ n (Bose.lower p ψ) z =
    wave L H θ (n+1) ψ (Box.cons (tile p) z) / scalar (loc p.1) p.2 := by
  rw [wave_cons,probe_sample h,map_smul,Pi.smul_apply,smul_eq_mul,
    mul_div_cancel_left₀ _ (scalar_ne _ _)]

theorem exclusion_removal (hf : Exclusion n f) (hn : ∀ i, Sector n (F i))
    (hl : ∀ i, Low (plane L H θ) (F i))
    (hw : ∀ i z, wave L H θ n (F i) z = values L H (fun x => f (Box.cons x z)) i) :
    (∀ i j, Bose.lower i (F j) = Bose.lower j (F i)) ∧ (∀ i, Bose.lower i (F i) = 0) := by
  cases n with
  | zero =>
    exact ⟨fun i j => (take_none (hn j) i).trans (take_none (hn i) j).symm,
      fun i => take_none (hn i) i⟩
  | succ n =>
    rw [Exclusion] at hf
    constructor
    · intro i j
      apply sub_eq_zero.mp
      apply wave_injective (((hl j).removal i).sub ((hl i).removal j))
        ((take_site (hn j) i).sub (take_site (hn i) j))
      funext z
      rw [map_sub,Pi.sub_apply,Pi.zero_apply,sub_eq_zero,wave_site (hl j),
        wave_site (hl i),hw,hw,values,values]
      rw [hf.1,div_right_comm]
    intro i
    apply wave_injective ((hl i).removal i) (take_site (hn i) i)
    funext z
    rw [wave_site (hl i),hw,values,hf.2,zero_div,zero_div,Pi.zero_apply]

end FCI.Bose
