module

public import FCI.Lift

/-!
# A derivative criterion on analytic wave functions
-/

@[expose] public section
noncomputable section
namespace FCI.Box
open Fock Jets

def Diagonal : (n : ℕ) → (Points n → ℂ) → Prop
  | 0, _ => True
  | 1, _ => True
  | n+2, f => ∀ z (w : Points n), deriv (fun x => f (cons x (cons z w))) z = 0

variable {L H n : ℕ} {θ : Twist} {ψ : State (Orb (Cell L H))}

theorem wave_pair (θ : Twist) (ψ : State (Orb (Cell L H))) (z : ℂ) (w : Points n) :
    deriv (fun x => wave L H θ (n+2) ψ (cons x (cons z w))) z =
      wave L H θ n (Jets.pair (row θ) ψ z) w := by
  simp only [wave_cons]
  let B := ((measureRow L H θ n w).comp (modes L H θ z 0)).toContinuousLinearMap
  exact (B.hasFDerivAt.comp_hasDerivAt z (single (row_diff θ) 0 ψ z)).deriv

theorem wave_zero_mode (hn : Sector n ψ) (hl : Low θ ψ)
    (hd : Diagonal n (wave L H θ n ψ)) : ZeroMode θ n ψ := by
  refine ⟨hn,hl,fun z => ?_⟩
  change modes L H θ z 0 (modes L H θ z 1 ψ) = 0
  match n with
  | 0 =>
    have he : modes L H θ z 1 ψ = 0 := hn.empty _
    rw [he,map_zero]
  | 1 =>
    have he : Sector 0 (modes L H θ z 1 ψ) := hn.mode _
    exact he.empty _
  | n+2 =>
    have h' : Sector n (Jets.pair (row θ) ψ z) := (hn.mode _).mode _
    apply wave_injective (hl.w2 z 0 0 1) h'
    funext w
    change wave L H θ n (Jets.pair (row θ) ψ z) w = 0
    rw [← wave_pair]
    exact hd z w

def images (L H : ℕ) (θ : Twist) (n : ℕ) : Submodule ℂ (Points n → ℂ) :=
  (ground L H θ n).map (wave L H θ n)

theorem in_images [NeZero L] [NeZero H] {f : Points n → ℂ}
    (hf : Compatible L H θ n f) (hd : Diagonal n f) : f ∈ images L H θ n := by
  obtain ⟨U⟩ := chart_exists L H θ
  obtain ⟨ψ,hn,hl,rfl⟩ := represent U hf
  exact ⟨ψ, wave_zero_mode hn hl hd,rfl⟩

theorem images_finrank (L H : ℕ) (θ : Twist) (n : ℕ) :
    Module.finrank ℂ (images L H θ n) = Module.finrank ℂ (ground L H θ n) := by
  rw [images, ← LinearMap.range_domRestrict]
  apply LinearMap.finrank_range_of_inj
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro ψ he
  have h : ZeroMode θ n ψ.val := ψ.property
  exact Subtype.ext (wave_injective h.low h.sector he)

end FCI.Box
