module

public import FCI.Growth
public import FCI.Sector

/-!
# Removing particles in the lower band

Only physical annihilation operators occur here. Every upper-band
annihilator kills a vector obtained by taking any number of jets.
-/

@[expose] public section
noncomputable section
open Finset
open scoped ComplexConjugate
namespace FCI.Box
open _root_.FCI.Frame Fock Jets

variable {L H : ℕ} {θ : Twist} {ψ φ : State (Orb (Cell L H))}

theorem low_iff [NeZero L] [NeZero H] :
    Low θ ψ ↔ energy (dΓ (1-lower L H θ)) ψ = 0 := by
  rw [(lower_proj θ).compl.count, sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp [Low]

theorem Low.add (h : Low θ ψ) (h' : Low θ φ) : Low θ (ψ+φ) := by
  intro i
  rw [map_add, h i, h' i, add_zero]

theorem Low.mode (h : Low θ ψ) (v : Orb (Cell L H) → ℂ) : Low θ (mode v ψ) := by
  intro i
  rw [mode_mode, h i, map_zero, neg_zero]

theorem Low.jet (h : Low θ ψ) (z : ℂ) (i : ℕ) : Low θ (modes L H θ z i ψ) :=
  h.mode _

theorem Low.w2 (h : Low θ ψ) (z : ℂ) (n i j : ℕ) :
    Low θ (w₂ (modes L H θ z) ψ n i j) := by
  induction n generalizing i j with
  | zero => exact (h.jet z j).jet z i
  | succ n ih => exact (ih _ _).add (ih _ _)

theorem Low.w3 (h : Low θ ψ) (z : ℂ) (n i j k : ℕ) :
    Low θ (w₃ (modes L H θ z) ψ n i j k) := by
  induction n generalizing i j k with
  | zero => exact ((h.jet z k).jet z j).jet z i
  | succ n ih => exact ((ih _ _ _).add (ih _ _ _)).add (ih _ _ _)

theorem Low.project (h : Low θ ψ) (i : Orb (Cell L H)) :
    Fock.mode (lower L H θ i) ψ = ann i ψ := by
  rw [Fock.split (lower L H θ) i, LinearMap.add_apply, h i, add_zero]

theorem Low.base (h : Low θ ψ) (x : Cell L H) :
    modes L H θ (Z (loc x)) 0 ψ = factor (loc x) 0 • ann (x,0) ψ := by
  rw [modes, sample_first, LinearMap.smul_apply, h.project]

theorem Low.next (h : Low θ ψ) (x : Cell L H) :
    modes L H θ (Z (loc x)) 1 ψ = factor (loc x) 1 • ann (x,1) ψ +
      conj (Z (loc x)) • modes L H θ (Z (loc x)) 0 ψ := by
  rw [modes, sample_second, LinearMap.add_apply, LinearMap.smul_apply, h.project,
    LinearMap.smul_apply]

theorem twist_ne (θ : Twist) (L H : ℕ) (j : Site) (w : ℂ) :
    twistFactor θ L H j w ≠ 0 := by
  rw [← norm_pos_iff, twist_norm]
  exact Real.exp_pos _

theorem Low.kill_base (h : Low θ ψ) {x : Cell L H} {j : Site}
    (h0 : modes L H θ (point x j) 0 ψ = 0) : ann (x,0) ψ = 0 := by
  rw [point, shift_zero, LinearMap.smul_apply, h.base, ← mul_smul] at h0
  exact (smul_eq_zero.mp h0).resolve_left (mul_ne_zero (twist_ne _ _ _ _ _) (factor_ne _ _))

theorem Low.kill_next (h : Low θ ψ) {x : Cell L H} {j : Site}
    (h0 : modes L H θ (point x j) 0 ψ = 0) (h1 : modes L H θ (point x j) 1 ψ = 0) :
    ann (x,1) ψ = 0 := by
  rw [point, shift_one, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.smul_apply,
    h.next, h.base, h.kill_base h0, smul_zero, smul_zero, smul_zero, add_zero, add_zero,
    ← mul_smul] at h1
  exact (smul_eq_zero.mp h1).resolve_left (mul_ne_zero (twist_ne _ _ _ _ _) (factor_ne _ _))

theorem Low.hard (h : Low θ ψ) (hd : NoDouble ψ) (x : Cell L H) (j : Site) :
    Hard (modes L H θ (point x j)) ψ := by
  change Jets.pair (row θ) ψ (point x j) = 0
  have hu := (h.mode (lower L H θ (x,0))).project (x,1)
  rw [point, shift_pair, sample_pair, hu, h.project, hd x, smul_zero, smul_zero]

end FCI.Box
