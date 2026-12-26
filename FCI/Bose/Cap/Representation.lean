module

public import FCI.Bose.Cap.Grid

/-!
# Polarization of the exact finite representations
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Cap
open Canonical Hol
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K n : ℕ}
    {i j : ι} {v w : Ket ι K} {f : ι → ℂ}
variable {p q : Word ι} {s : Config ι K} {c : ℕ} {a : ℝ}
variable {X Y : Word ι → ℂ} {far : Bool}
variable {σ : Type} [Fintype σ] {D : σ → Word ι → ℂ} {A : Ket ι K → Ket ι K}
    {T : ℝ} {d : σ → ι → Bool}

theorem polar (A : Act ι K) (h : A.IsSymmetric) (v w : Ket ι K) :
    ip (v+w) (A (v+w)) = ip v (A v) + 2 * ip w (A v) + ip w (A w) := by
  have he : ip v (A w) = ip w (A v) := by rw [ip_swap,ip,h]; rfl
  rw [map_add,ip,inner_add_left,inner_add_right,inner_add_right,Complex.add_re,Complex.add_re,
    Complex.add_re,← ip,← ip,← ip,← ip,he]
  ring

theorem represented (A : Act ι K) (h : A.IsSymmetric)
    (he : ∀ v, (∑ z, ‖detect K (D z) v‖^2) = ip v (A v)) : Represents D A := by
  intro v w
  have ht (z) : ‖detect K (D z) (v+w)‖^2 = ‖detect K (D z) v‖^2 +
      2*ip (detect K (D z) w) (detect K (D z) v) + ‖detect K (D z) w‖^2 := by
    rw [map_add,norm_add_sq (𝕜:=ℂ),ip_swap]
    rfl
  have hi := he (v+w)
  simp only [ht,sum_add_distrib,←mul_sum,he v,he w,polar A h] at hi
  linarith only [hi]

open Box
variable {L H : ℕ} {t : Twist} (G : Grid L H K t) [NeZero L] [NeZero H]

theorem Grid.rep : Represents G.all (base (K:=K) t) := by
  exact represented (combined L H K t) (combined_symm t)
    (fun v => by rw [combined_ip,G.all_sum])

theorem Grid.contacts : Represents G.pairs (fun v : Full L H K => fullOp t v) := by
  exact represented (interaction L H K t) (interaction_symm t)
    (fun v => by rw [interaction_apply,full_diag,G.pair_sum])

end FCI.Bose.Cap
