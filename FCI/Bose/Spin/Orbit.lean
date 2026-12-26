module

public import FCI.Bose.Spin.Cone

/-!
# Spin observables. Both time directions of Heisenberg evolution under an extensive Hamiltonian
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Cooling Box Screen Fock Flow Flow.Resolution MeasureTheory Metric Radius
variable {L H : ℕ} {r V M N R D δ : ℝ} {x y c : Cell L H}
  {A B K : EndC L H} {S T : Finset (Cell L H)} {d : Scale L H r V} {t : ℝ}

theorem Distributed.add (h : Distributed d M A) (k : Distributed d N B) :
    Distributed d (M+N) (A+B) := by
  obtain ⟨F,hf,rfl⟩ := h
  obtain ⟨J,hj,rfl⟩ := k
  exact ⟨fun x => F x + J x,fun x => (hf x).plus (hj x),sum_add_distrib⟩

theorem Distributed.mono (h : Distributed d M A) (he : M ≤ N) :
    Distributed d N A := by
  obtain ⟨F,hf,rfl⟩ := h
  exact ⟨F,fun x => (hf x).mono he,rfl⟩

theorem Distributed.mul (h : Distributed d M A) (z : ℂ) :
    Distributed d (‖z‖*M) (z • A) := by
  obtain ⟨F,hf,rfl⟩ := h
  exact ⟨fun x => z • F x,fun x => (hf x).smul z,(smul_sum ..).symm⟩

theorem Distributed.imag (h : Distributed d M A) : Distributed d M (Complex.I • A) := by
  simpa only [Complex.norm_I,one_mul] using h.mul Complex.I

theorem Distributed.forward (h : Distributed d M K) (hm : 0 ≤ M) (hk : star K = K)
    (ht : 0 ≤ t) (A : EndC L H) :
    DrivenOn d M t (fun _ => Complex.I • K) (orbit K A) :=
  ⟨ht,hm,orbit_deriv K A,fun _ _ => imaginary hk,fun _ _ => h.imag⟩

theorem Distributed.reverse (h : Distributed d M K) (hm : 0 ≤ M) (hk : star K = K)
    (ht : t ≤ 0) (A : EndC L H) :
    DrivenOn d M (-t) (fun _ => -(Complex.I • K)) (fun s => orbit K A (-s)) := by
  refine ⟨neg_nonneg.mpr ht,hm,fun s => ?_,fun _ _ => ?_,fun _ _ => h.imag.neg⟩
  · have he := (orbit_deriv K A (-s)).scomp s (hasDerivAt_id' s).neg
    have hi (X Y : EndC L H) : adjointAction (-X) Y = -adjointAction X Y := by
      rw [action,action,neg_mul,mul_neg,neg_sub_neg,neg_sub]
    rw [hi]
    simpa only [Function.comp_def,neg_smul,one_smul] using! he
  · rw [star_neg (Complex.I • K),imaginary hk]

theorem Distributed.orbit_error (h : Distributed d M K) (hm : 0 ≤ M)
    (hk : star K = K) (ha : Series d x N A) (t R : ℝ) :
    error (Supported.space (sites (d.region x R)) 0) (orbit K A t) ≤
      N*V*exp ((Radius.speed V M+1)*|t|-(r/2)*R) := by
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht]
    exact (h.forward hm hk ht A).region (c := x) (N := N) (by rw [orbit_zero]; exact ha) R
  have he := (h.reverse hm hk ht A).region (c := x) (N := N)
    (by rw [neg_zero,orbit_zero]; exact ha) R
  rwa [neg_neg,← abs_of_nonpos ht] at he


end FCI.Bose.Spin
