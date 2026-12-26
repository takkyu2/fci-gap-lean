module

public import FCI.SpectralFamily

/-!
# Identifying a transported frame with the physical spectral projector
-/

@[expose] public section
noncomputable section
open Real Module Matrix Finset Filter Topology
open scoped ContDiff
namespace FCI.Box
open Level Berry Fock
namespace SpectralBand

variable {L H N : ℕ} {A B : Module.End ℂ (Space L H)}
    {P Q : Matrix (Config L H) (Config L H) ℂ} {a c d δ η : ℝ}
    {K J : Operators L H} {T U : Family L H}

abbrev Columns (L H : ℕ) := Twist → Matrix (Config L H) (Fin 3) ℂ

variable {Y : Columns L H}

structure Twisted (Y : Columns L H) : Prop where
  basis : Berry.Frame Y
  x : ∃ S : Matrix (Fin 3) (Fin 3) ℂ, ∀ t, Y (turnX t) = cis (t.2/6) • (Y t * S)
  y : ∃ S : Matrix (Fin 3) (Fin 3) ℂ, ∀ t, Y (turnY t) = cis (-t.1/6) • (Y t * S)

structure Framed (N : ℕ) (η δ : ℝ) (K : Operators L H) (T : Family L H)
    (Y : Columns L H) : Prop extends BandFamily N η δ K T where
  frame : Twisted Y
  fits : ∀ t, T t * Y t = Y t

namespace Framed
variable (h : Framed N η δ K T Y)
include h

theorem span (t : Twist) :
    LinearMap.range (Y t).toEuclideanLin = LinearMap.range (T t).toEuclideanLin := by
  have hi : Function.Injective (Y t).toEuclideanLin := by
    intro u v he
    exact PiLp.ext (congrFun (h.frame.basis.inj t (a₁ := ⇑u) (a₂ := ⇑v)
      (congrArg WithLp.ofLp he)))
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨x,rfl⟩
    refine ⟨(Y t).toEuclideanLin x,?_⟩
    have he : (T t * Y t).toEuclideanLin =
        (T t).toEuclideanLin.comp (Y t).toEuclideanLin := Matrix.toLpLin_mul 2 2 2 _ _
    exact LinearMap.congr_fun (he.symm.trans (congrArg Matrix.toEuclideanLin (h.fits t))) x
  · rw [LinearMap.finrank_range_of_inj hi,(h.physical t).rank]
    simp

theorem projector : proj Y = T := by
  funext t
  have hl : T t * proj Y t = proj Y t := by rw [proj,← Matrix.mul_assoc,h.fits]
  have hr : proj Y t * T t = T t := by
    apply mulVec_injective
    funext v
    rw [← mulVec_mulVec,h.frame.basis.fixed]
    obtain ⟨w,hw⟩ := (h.span t).ge (LinearMap.mem_range_self (T t).toEuclideanLin
      (WithLp.toLp 2 v))
    exact ⟨⇑w,congrArg WithLp.ofLp hw⟩
  have he := congrArg Matrix.conjTranspose hl
  rw [conjTranspose_mul,Berry.Frame.adj,(h.physical t).adj,hr] at he
  exact he.symm

theorem flux : chern T = 1 ∧ avg (equalHall T) = 1/3 := by
  obtain ⟨S,hx⟩ := h.frame.x
  obtain ⟨D,hy⟩ := h.frame.y
  rw [← h.projector]
  exact h.frame.basis.flux
    (h.frame.basis.edgeX S hx (fun t => by rw [h.projector,h.first]))
    (h.frame.basis.edgeY D hy (fun t => by rw [h.projector,h.second]))

end Framed

end SpectralBand
end FCI.Box
