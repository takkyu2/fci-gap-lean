module

public import FCI.Wave

/-!
# Lifting separately holomorphic alternating data to the physical space

It suffices to require the swap of the first two arguments and recurse
after fixing the first argument. No sign convention for a determinant
basis of Fock space is needed.
-/

@[expose] public section
noncomputable section
namespace FCI.Box
open Fock Jets

def Skew : (n : ℕ) → (Points (n+1) → ℂ) → Prop
  | 0, _ => True
  | n+1, f => ∀ x y (w : Points n), f (cons x (cons y w)) = -f (cons y (cons x w))

def Compatible (L H : ℕ) (θ : Twist) : (n : ℕ) → (Points n → ℂ) → Prop
  | 0, _ => True
  | n+1, f => (∀ z, Section L H θ (fun x => f (cons x z))) ∧ Skew n f ∧
      ∀ x, Compatible L H θ n (fun z => f (cons x z))

variable {L H n : ℕ} {θ : Twist} {ψ : State (Orb (Cell L H))}

theorem wave_skew (U : Chart L H θ) {F : Cell L H → State (Orb (Cell L H))}
    {f : Points (n+1) → ℂ} (hs : Skew n f)
    (hn : ∀ i, Sector n (F i)) (hl : ∀ i, Low θ (F i))
    (hw : ∀ i, wave L H θ n (F i) = fun z => f (cons (U.sites i) z)) (i j : Cell L H) :
    U.take i (F j) = -U.take j (F i) := by
  cases n with
  | zero =>
    have he (x y) : U.take x (F y) = 0 := (hn y).empty _
    rw [he, he, neg_zero]
  | succ n =>
    have hsec (x y) : Sector n (U.take x (F y)) := (hn y).mode _
    have hlow (x y) : Low θ (U.take x (F y)) := (hl y).jet _ 0
    have hneg : -U.take j (F i) = (-1:ℂ) • U.take j (F i) := (neg_one_smul _ _).symm
    rw [hneg]
    apply sub_eq_zero.mp
    apply wave_injective ((hlow i j).sub ((hlow j i).smul _)) ((hsec i j).sub ((hsec j i).smul _))
    funext w
    rw [map_sub,map_smul,neg_one_smul,Pi.sub_apply,Pi.neg_apply,Pi.zero_apply,sub_eq_zero]
    change wave L H θ n (oneRow θ (F j) (U.sites i)) w =
      -wave L H θ n (oneRow θ (F i) (U.sites j)) w
    rw [← wave_cons, ← wave_cons,hw,hw]
    exact hs _ _ _

theorem represent (U : Chart L H θ) {f : Points n → ℂ} (hf : Compatible L H θ n f) :
    ∃ ψ, Sector n ψ ∧ Low θ ψ ∧ wave L H θ n ψ = f := by
  induction n with
  | zero =>
    let u := vacuum (Orb (Cell L H))
    have h : Sector 0 u := vacuum_sector _
    refine ⟨f 0 • u,h.smul _,fun _ => (h.smul _).empty _,?_⟩
    funext z
    have hz : z = 0 := Subsingleton.elim _ _
    rw [hz,wave_zero]
    simp [u,vacuum]
  | succ n ih =>
    rw [Compatible] at hf
    choose F hn hl hw using fun i => ih (hf.2.2 (U.sites i))
    obtain ⟨ψ,hψ,lψ,he⟩ := U.solve hn hl (wave_skew U hf.2.1 hn hl hw)
    refine ⟨ψ,hψ,lψ,?_⟩
    funext z
    let w := Fin.tail z
    have h : (fun x => wave L H θ (n+1) ψ (cons x w)) = fun x => f (cons x w) := by
      apply U.unique.ext (wave_section θ ψ w) (hf.1 w)
      intro i
      rw [wave_cons]
      change wave L H θ n (U.take i ψ) w = _
      rw [he,hw]
    simpa only [w,decompose] using congrFun h (z 0)

end FCI.Box
