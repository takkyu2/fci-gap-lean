module

public import FCI.Bose.Spin.Distribution

/-!
# Spin observables. Uniform propagation for an explicitly time-dependent Hamiltonian
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Cooling Box Screen Fock Flow Flow.Resolution MeasureTheory Metric Radius
variable {L H : ℕ} {r V M N R D δ : ℝ} {x y c : Cell L H}
  {A B K : EndC L H} {S T : Finset (Cell L H)} {d : Scale L H r V} {t : ℝ}

theorem Series.full (h : Series d x M A) : Supported (sites univ) 0 A := by
  induction h with
  | atom hr ha => exact ha.mono (sites_mono (subset_univ _))
  | plus _ _ hi hj => exact hi.add hj
  | mono _ _ hi => exact hi

theorem Distributed.full (h : Distributed d M K) : Supported (sites univ) 0 K := by
  obtain ⟨F,hf,rfl⟩ := h
  exact Supported.sum fun i _ => (hf i).full

variable {f G : ℝ → EndC L H} {t : ℝ}

structure DrivenOn (d : Scale L H r V) (M t : ℝ) (G f : ℝ → EndC L H) : Prop where
  time : 0 ≤ t
  cost : 0 ≤ M
  deriv : ∀ s, HasDerivAt f (adjointAction (G s) (f s)) s
  skew : ∀ s ∈ Set.Icc 0 t, star (G s) = -G s
  localize : ∀ s ∈ Set.Icc 0 t, Distributed d M (G s)

theorem DrivenOn.full (h : DrivenOn d M t G f) (he : Supported (sites univ) 0 (f 0)) :
    error (Supported.space (sites univ) 0) (f t) = 0 := by
  refine le_antisymm (le_trans (cone (S := fun _ : Unit => Supported.space (sites univ) 0)
    (w := fun _ => 1) (C := 0) h.time (M := 0) le_rfl (fun _ => zero_lt_one)
    h.deriv (fun _ => ?_) (fun s hs => ?_) ()) (by rw [zero_mul,zero_mul])) infDist_nonneg
  · rw [error,infDist_zero_of_mem (show f 0 ∈ (Supported.space (sites (univ : Finset (Cell L H))) 0 : Set (EndC L H)) from he),
      zero_mul]
  · intro D _ _ _
    exact ⟨adjointAction (G s),fun _ hy => action_preserves (h.localize s hs).full hy,
      action_contracts (h.skew s hs),by rw [sub_self,norm_zero,zero_mul,zero_mul]⟩

theorem DrivenOn.propagate (h : DrivenOn d M t G f) (he : Series d c N (f 0))
    (S : Finset (Cell L H)) :
    error (away S) (f t) ≤ N * exp ((Radius.speed V M+1)*t) * d.mass c S := by
  rcases S.eq_empty_or_nonempty with rfl|hs
  · rw [away,compl_empty,h.full he.full,Scale.mass,sum_empty,mul_zero]
  exact cone (S := spaces L H) (w := Radius.cost d c) h.time he.nn
    (fun T => d.mass_pos c T.property) h.deriv
    (fun T => he.bound T.val T.property)
    (fun s hs => (h.localize s hs).compare (h.skew s hs) h.cost c (f s)) ⟨S,hs⟩

theorem DrivenOn.region (h : DrivenOn d M t G f) (he : Series d c N (f 0)) (R : ℝ) :
    error (Supported.space (sites (d.region c R)) 0) (f t) ≤
      N*V*exp ((Radius.speed V M+1)*t-(r/2)*R) := by
  have hi := h.propagate he (d.region c R)ᶜ
  rw [away,compl_compl] at hi
  refine hi.trans ((mul_le_mul_of_nonneg_left (d.mass_outside c R)
    (mul_nonneg he.nn (exp_pos _).le)).trans_eq ?_)
  rw [sub_eq_add_neg,exp_add,neg_mul]
  ring


end FCI.Bose.Spin
