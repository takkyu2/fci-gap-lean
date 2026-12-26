module

public import FCI.Flux

/-!
# Integrating the boundary terms of a rank-two frame
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped ContDiff InnerProductSpace ComplexConjugate
namespace FCI.Bose
open Fock
open _root_.FCI.Frame Box

open Berry MeasureTheory

variable {U : Type*} [Fintype U]

theorem equal_mean (P : Twist → Matrix U U ℂ) :
    avg (equalHall P) = chern P / 2 := by
  unfold avg equalHall chern
  rw [integral_const_mul]
  push_cast
  have hp := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  field_simp


end FCI.Bose
namespace FCI.Berry
open Box Matrix MeasureTheory

variable {U : Type*} [Fintype U]

open Real in
theorem Frame.pairX {F : Twist → Matrix U (Fin 2) ℂ} (h : Frame F)
    (S : Matrix (Fin 2) (Fin 2) ℂ)
    (ht : ∀ t, F (turnX t) = cis (t.2/4) • (F t * S))
    (hp : ∀ t, proj F (turnX t) = proj F t) (t : Twist) :
    connection F dy (turnX t) - connection F dy t = Complex.I / 2 := by
  have he (x : Twist) : x + (2*π,0) = turnX x := by simp [turnX,Prod.ext_iff]
  have hj (x : Twist) : F (x+(2*π,0)) = F x * gauge sndC (Complex.I/4) S x := by
    rw [he,ht,gauge,Matrix.mul_smul,cis]
    congr 2
    change ((x.2/4:ℝ):ℂ) * Complex.I = (x.2:ℂ)*(Complex.I/4)
    push_cast
    ring
  rw [← he,h.edge _ (show sndC dy = 1 by simp [sndC,dy]) _ S hj (by simpa only [he])]
  simp
  ring

open Real in
theorem Frame.pairY {F : Twist → Matrix U (Fin 2) ℂ} (h : Frame F)
    (S : Matrix (Fin 2) (Fin 2) ℂ)
    (ht : ∀ t, F (turnY t) = cis (-t.1/4) • (F t * S))
    (hp : ∀ t, proj F (turnY t) = proj F t) (t : Twist) :
    connection F dx (turnY t) - connection F dx t = -(Complex.I / 2) := by
  have he (x : Twist) : x + (0,2*π) = turnY x := by simp [turnY,Prod.ext_iff]
  have hj (x : Twist) : F (x+(0,2*π)) = F x * gauge fstC (-Complex.I/4) S x := by
    rw [he,ht,gauge,Matrix.mul_smul,cis]
    congr 2
    change ((-x.1/4:ℝ):ℂ) * Complex.I = (x.1:ℂ)*(-Complex.I/4)
    push_cast
    ring
  rw [← he,h.edge _ (show fstC dx = 1 by simp [fstC,dx]) _ S hj (by simpa only [he])]
  simp
  ring

theorem Frame.pairFlux {Y : Twist → Matrix U (Fin 2) ℂ} (h : Frame Y)
    (hx : ∀ t, connection Y dy (turnX t) - connection Y dy t = Complex.I / 2)
    (hy : ∀ t, connection Y dx (turnY t) - connection Y dx t = -(Complex.I / 2)) :
    chern (proj Y) = 1 ∧ avg (Bose.equalHall (proj Y)) = 1/2 := by
  have hc : chern (proj Y) = 1 := by
    rw [chern,funext h.curl,integral_sub
      (integrable_cell (smooth_deriv (h.smooth_conn dy) dx).continuous)
      (integrable_cell (smooth_deriv (h.smooth_conn dx) dy).continuous),
      sweepX (h.smooth_conn dy) _ hx,sweepY (h.smooth_conn dx) _ hy]
    have hp := Complex.ofReal_ne_zero.mpr pi_pos.ne'
    field_simp
    ring
  exact ⟨hc,by rw [Bose.equal_mean,hc]⟩

end FCI.Berry
