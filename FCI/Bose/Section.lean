module

public import FCI.Bose.Coincidence
public import FCI.Unisolvent

/-!
# Squaring maps the bosonic section to the integral-degree doubled torus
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

structure Sheet (L H : ℕ) (θ : Twist) (f : ℂ → ℂ) : Prop where
  entire : Differentiable ℂ f
  rule : ∀ z j, f (z + offset (2*L) H j) = seam θ L H j z * f z

theorem assay_sheet (θ : Twist) (p : Orb (Cell L H)) : Sheet L H θ (assay θ p) :=
  ⟨assay_diff θ p,fun z j => assay_turn θ p j z⟩

theorem parity_even (L H : ℕ) (j : Site) : parity (turn (2*L) H j) = 1 := by
  apply ite_eq_left
  rw [← Int.even_iff]
  simp only [turn,Nat.cast_mul,Nat.cast_ofNat]
  exact ((even_two.mul_right _).mul_right _).mul_right _

theorem seam_sq (θ : Twist) (L H : ℕ) (j : Site) (w : ℂ) :
    seam θ L H j w ^ 2 = twistFactor (θ+θ) (2*L) H j w := by
  have hp : (parity (turn L H j):ℂ)^2 = 1 := by
    unfold parity
    split <;> norm_num
  rw [seam,twistFactor,parity_even,Complex.ofReal_one,one_mul,mul_pow,mul_pow,
    hp,one_mul,sq (Complex.exp _),← Complex.exp_add,add_halves,pos_turn]
  simp only [Prod.fst_add,Prod.snd_add,add_mul,cis_add,map_mul,sq]
  ring

variable {f : ℂ → ℂ} {I : Type} {t : I → ℂ} {b : I → ℕ}

theorem Sheet.square (h : Sheet L H θ f) : Section (2*L) H (θ+θ) (fun z => f z^2) := by
  refine ⟨h.entire.pow 2,fun z j => ?_⟩
  rw [h.rule,mul_pow,seam_sq]

def Resolves (L H : ℕ) (θ : Twist) (t : I → ℂ) (b : I → ℕ) :=
  ∀ f, Sheet L H θ f → Vanishes (2*L) H t b f → f = 0

theorem resolves [Fintype I] [NeZero L] [NeZero H] (θ : Twist)
    (ht : Distinct (2*L) H t) (hb : ∀ i, 0 < b i) (hs : ∑ i, b i = L*H) :
    ∃ u : I → ℂ, Distinct (2*L) H u ∧ Resolves L H θ u b := by
  have hn : ∑ i, 2*b i = 2*L*H := by rw [← Finset.mul_sum,hs,mul_assoc]
  obtain ⟨u,hu,hd⟩ := determines (θ+θ) ht (fun i => Nat.mul_pos (by decide) (hb i)) hn
  refine ⟨u,hu,fun f hf hv => ?_⟩
  have hq := hd _ hf.square (by simpa only [one_mul] using hv.scaled_square hf.entire 1)
  funext z
  simpa using congrFun hq z

end FCI.Bose
