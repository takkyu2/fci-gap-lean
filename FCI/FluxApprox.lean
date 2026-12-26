module

public import FCI.FluxSum

/-!
# A fixed family of local probes for all twists at once
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
namespace FCI.Box
open Cooling Fock Screen Flow Flow.Resolution
namespace Flux

variable {L H : ℕ} [NeZero L] [NeZero H] {r R ρ δ η m b M ε : ℝ}
    {A B C D K J U : EndC L H} {x y : Cell L H} {V : Submodule ℂ (Space L H)}
    {n : ℕ} {t : Twist}
variable {X Y P G : EndC L H} {d : Twist} {c s : ℝ}
variable {F Q : Field L H} {W : Cell L H → Field L H}
variable {Y₁ Y₂ : Terms L H}

namespace Phase

variable (p : Phase F Q δ R ε n) (w : Flat F W R M) (h : Budget L H n δ M)
include p h

theorem atom_size (ha : ‖A‖ ≤ M) (he : ‖driver (F 0) δ A n-B‖ ≤ ε*‖A‖*(n*duration δ)) :
    ‖B‖ ≤ 2*M^2 := by
  have hm := zero_le_one.trans h.one
  have hi := driver_norm (p.reach 0).self p.gap A n
  have ht := duration_pos p.gap
  have hh : ‖driver (F 0) δ A n‖ ≤ M*M := hi.trans (by gcongr; exact h.time)
  have hl : ‖driver (F 0) δ A n - B‖ ≤ 1*M*M :=
    he.trans (by gcongr; exact p.small; exact h.time)
  have hx := norm_le_norm_sub_add B (driver (F 0) δ A n)
  rw [norm_sub_rev] at hx
  linarith only [hx,hl,hh]

include w

theorem atom_approx (hx : Disk x (R/16) A) (ha : ‖A‖ ≤ M)
    (he : ‖driver (F 0) δ A n-B‖ ≤ ε*‖A‖*(n*duration δ)) (t : Twist) :
    ‖driver (F t) δ (phased W x A t) n - phased W x B t‖ ≤ 3*M^4*ε := by
  have hm := zero_le_one.trans h.one
  have ht := duration_pos p.gap
  have hu := p.positive
  have hs : star (phased W x (F 0) t) = phased W x (F 0) t := by
    rw [phased,Flow.pull_star,(p.reach 0).self]
  obtain ⟨hd,hb⟩ := w.remote x t
  have hi := (p.reach t).change (w.keep x t hx) hs hd
  have hl := (w.norm x A t).trans ha
  have hc := (pull_norm (w.unit x t) (driver (F 0) δ A n-B)).trans he
  rw [map_sub,pull_driver (w.unit x t)] at hc
  have hj : 2*‖F t - phased W x (F 0) t‖*(ε*‖phased W x A t‖)*(n*duration δ)^2 ≤
      2*M*(ε*M)*M^2 := by gcongr; exact h.time
  have hk : ε*‖A‖*(n*duration δ) ≤ ε*M*M := by gcongr; exact h.time
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (hi.trans hj) (hc.trans hk)).trans ?_)
  have he' := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one (by decide : 2 ≤ 4)) hu.le
  linarith only [he']

theorem local_driver (hy : Localized (R/16) M Y₁) :
    ∃ Z, Localized R (2*M^2) Z ∧ ∀ t,
      ‖driver (F t) δ (total W Y₁ t) n - total W Z t‖ ≤ 3*M^5*ε := by
  choose Z hz he using (fun x => (p.reach 0).approximate (hy.disk x))
  refine ⟨Z,⟨hz,fun x => p.atom_size h (hy.norm x) (he x)⟩,fun t => ?_⟩
  rw [total,total,driver_sum,← sum_sub_distrib]
  exact (sum_bound h (fun x => p.atom_approx w h (hy.disk x) (hy.norm x) (he x) t)).trans_eq
    (by ring)

end Phase

end Flux
end FCI.Box
