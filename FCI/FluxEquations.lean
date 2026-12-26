module

public import FCI.FluxAlong

/-!
# Differentiating the projector and the physical Hamiltonian identities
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

omit [NeZero L] [NeZero H]

theorem Along.star_eq (h : Along F d t A) (hs : ∀ t, star (F t) = F t) : star A = A := by
  unfold Along at h
  have hi := h.star
  simp only [hs] at hi
  exact hi.unique h

theorem Along.product (h : Along F d t A) (k : Along Q d t X) :
    Along (fun s => F s*Q s) d t (A*Q t + F t*X) := by
  unfold Along at *
  simpa only [zero_smul,add_zero] using! h.mul k

theorem along_variation (hf : Along F d t A) (hp : Along Q d t X)
    (hh : ∀ t, star (F t) = F t) (hs : ∀ t, star (Q t) = Q t)
    (hi : ∀ t, Q t * Q t = Q t) (hc : ∀ t, Commute (Q t) (F t)) :
    Variation (F t) (Q t) A X := by
  refine ⟨hf.star_eq hh,hp.star_eq hs,?_,?_⟩
  · have he := hp.product hp
    rw [show (fun s => Q s * Q s) = Q from funext hi] at he
    exact HasDerivAt.unique he hp
  have he := hf.product hp
  rw [show (fun s => F s * Q s) = (fun s => Q s * F s) from funext fun s => (hc s).eq.symm] at he
  have hz : A * Q t + F t * X = X * F t + Q t * A := HasDerivAt.unique he (hp.product hf)
  rw [action,bracket]
  exact sub_eq_iff_eq_add.mpr (by rw [eq_sub_iff_add_eq'.mpr hz]; abel)

end Flux
end FCI.Box
