module

public import FCI.Bose.Zero
public import FCI.Bose.Section

/-!
# First jets at a collision and under translation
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

variable {I : Type} {t : I → ℂ} {b : I → ℕ} {a : ℂ}

def jet (L H : ℕ) (θ : Twist) (z : ℂ) (i : ℕ) :=
  if i = 0 then probe L H θ z else probeFirst L H θ z

def Pin (θ : Twist) (t : I → ℂ) (b : I → ℕ) (ψ : Space L H) :=
  ∀ x i, i < b x → jet L H θ (t x) i ψ = 0

theorem jet_comm (θ : Twist) (w z : ℂ) (i j : ℕ) (ψ : Space L H) :
    jet L H θ w i (jet L H θ z j ψ) = jet L H θ z j (jet L H θ w i ψ) := by
  unfold jet
  split_ifs <;> exact row_comm _ _ _

theorem jet_velocity (θ : Twist) (ψ : Space L H) (z : ℂ) (i : ℕ) (hi : i < 2) :
    iteratedDeriv i (fun w => probe L H θ w ψ) z = jet L H θ z i ψ := by
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · rw [iteratedDeriv_zero]; rfl
  rw [iteratedDeriv_one,(probe_velocity θ ψ z).deriv]
  rfl

theorem Dark.collision (h : Dark θ n ψ) (z : ℂ) (i j : ℕ) (hij : i+j < 2) :
    jet L H θ z i (jet L H θ z j ψ) = 0 := by
  rcases (show (i=0 ∧ j=0) ∨ (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) by omega) with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h.pair z
  · rw [jet_comm]
    exact h.first z
  exact h.first z

theorem Pin.apply_jet (hp : Pin θ t b ψ) (z : ℂ) (i : ℕ) :
    Pin θ t b (Bose.jet L H θ z i ψ) := by
  intro x j h
  rw [jet_comm,hp x j h,map_zero]

theorem Pin.remove (hp : Pin θ t b ψ) (h : Dark θ n ψ) (z : ℂ) :
    Pin θ (Box.extend t z) (Box.extend b 2) (probe L H θ z ψ) := by
  rintro (_|x) i hi
  · change i < 2 at hi
    exact h.collision z i 0 (by omega)
  exact hp.apply_jet z 0 x i hi

theorem move_zero {k : ℕ} (hk : k < 2) (h : ∀ i ≤ k, jet L H θ z i ψ = 0) (s : Site) :
    jet L H θ (z+offset (2*L) H s) k ψ = 0 := by
  have h0 : probe L H θ z ψ = 0 := h 0 (Nat.zero_le _)
  rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
  · change probe L H θ (z+Z (turn (2*L) H s)) ψ = 0
    rw [probe_turn,h0,smul_zero]
  have h1 : probeFirst L H θ z ψ = 0 := h 1 le_rfl
  have hs : Differentiable ℂ (seam θ L H s) := by unfold seam; fun_prop
  have hf := ((hs z).hasDerivAt.smul (probe_velocity θ ψ z))
  have hg := (probe_velocity θ ψ (z+offset (2*L) H s)).scomp z
    ((hasDerivAt_id' z).add_const (offset (2*L) H s))
  simp only [Function.comp_def,offset,probe_turn,one_smul] at hg
  rw [h0,h1,smul_zero,smul_zero,zero_add] at hf
  exact hg.unique hf

theorem Pin.move (hp : Pin θ t b ψ) (hb : ∀ x, b x ≤ 2) {x : I} {k : ℕ}
    (hk : k < b x) (s : Site) : jet L H θ (t x+offset (2*L) H s) k ψ = 0 :=
  move_zero (hk.trans_le (hb x)) (fun i hi => hp x i (hi.trans_lt hk)) s

end FCI.Bose
