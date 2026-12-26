module

public import FCI.Bose.Arc.LightCone

/-!
# Real-time localization on the doubled spin lattice
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical.Arc
open Cooling Box Screen Fock Flow Flow.Resolution MeasureTheory Metric Radius

section
variable {L H : ℕ} {r V M N R D δ : ℝ} {x y c : Cell L H}
  {A B K : EndD L H} {S T : Finset (Cell L H)} {d : Scale L H r V} {t : ℝ}

def Distributed (d : Scale L H r V) (M : ℝ) (K : EndD L H) : Prop :=
  ∃ F : Cell L H → EndD L H, (∀ x, Series d x M (F x)) ∧ ∑ x, F x = K

theorem Distributed.neg (h : Distributed d M K) : Distributed d M (-K) := by
  obtain ⟨F,hf,rfl⟩ := h
  exact ⟨fun x => -F x,fun x => (hf x).neg,sum_neg_distrib F⟩

theorem Distributed.remove (h : Distributed d M K) (hk : star K = -K) (hm : 0 ≤ M)
    (hd : 0 ≤ D) (hc : Controlled d c D B) (S : Finset (Cell L H)) :
    ∃ Z : EndD L H, Spin.Supported (towers Sᶜ) 0 Z ∧ star Z = -Z ∧
      ‖adjointAction K B - adjointAction Z B‖ ≤ Radius.speed V M*D*d.mass c S := by
  obtain ⟨F,hf,he⟩ := h
  choose Z hz hs hu using fun x => (hf x).remove hd hc S
  refine ⟨∑ x, Z x,Spin.Supported.sum (fun i _ => hz i),?_,?_⟩
  · rw [ContinuousLinearMap.star_eq_adjoint,map_sum]; simp only [← ContinuousLinearMap.star_eq_adjoint,hs,sum_neg_distrib]
  have hi : adjointAction K B - adjointAction (∑ x, Z x) B =
      ∑ x, adjointAction (anti (F x) - Z x) B := by
    rw [← action_sum, sum_sub_distrib,← sum_anti,he,anti_fixed hk]
    simp only [action,sub_mul,mul_sub]
    abel
  rw [hi]
  refine (norm_sum_le ..).trans ((sum_le_sum (fun i _ => hu i)).trans ?_)
  rw [← mul_sum]
  have hv := d.size
  exact (mul_le_mul_of_nonneg_left (d.joint_sum c S)
    (by positivity : 0 ≤ 2*M*D*V)).trans_eq (by unfold Radius.speed; ring)

def spaces (L H : ℕ) (S : Test L H) := away S.val

theorem action_preserves (ha : Spin.Supported (towers S) 0 A) (hb : Spin.Supported (towers S) 0 B) :
    Spin.Supported (towers S) 0 (adjointAction A B) := by
  rw [action]
  exact (ha.mul hb).sub (hb.mul ha)

theorem Distributed.compare (h : Distributed d M K) (hk : star K = -K) (hm : 0 ≤ M)
    (c : Cell L H) (B : EndD L H) :
    Comparison (spaces L H) (Radius.cost d c) (Radius.speed V M) B (adjointAction K B) := by
  intro D hd hc S
  obtain ⟨Z,hz,hs,he⟩ := h.remove hk hm hd (c := c) (B := B)
    (fun T ht => hc ⟨T,ht⟩) S.val
  exact ⟨adjointAction Z,fun _ hb => action_preserves hz hb,action_contracts hs,he⟩
end

section
variable {L H : ℕ} {r V M N R D δ : ℝ} {x y c : Cell L H}
  {A B K : EndD L H} {S T : Finset (Cell L H)} {d : Scale L H r V} {t : ℝ}

theorem Series.full (h : Series d x M A) : Spin.Supported (towers univ) 0 A := by
  induction h with
  | atom hr ha => exact ha.mono (towers_mono (subset_univ _))
  | plus _ _ hi hj => exact hi.add hj
  | mono _ _ hi => exact hi

theorem Distributed.full (h : Distributed d M K) : Spin.Supported (towers univ) 0 K := by
  obtain ⟨F,hf,rfl⟩ := h
  exact Spin.Supported.sum fun i _ => (hf i).full

variable {f G : ℝ → EndD L H} {t : ℝ}

structure DrivenOn (d : Scale L H r V) (M t : ℝ) (G f : ℝ → EndD L H) : Prop where
  time : 0 ≤ t
  cost : 0 ≤ M
  deriv : ∀ s, HasDerivAt f (adjointAction (G s) (f s)) s
  skew : ∀ s ∈ Set.Icc 0 t, star (G s) = -G s
  localize : ∀ s ∈ Set.Icc 0 t, Distributed d M (G s)

theorem DrivenOn.full (h : DrivenOn d M t G f) (he : Spin.Supported (towers univ) 0 (f 0)) :
    error (Spin.Supported.space (towers univ) 0) (f t) = 0 := by
  refine le_antisymm (le_trans (cone (S := fun _ : Unit => Spin.Supported.space (towers univ) 0)
    (w := fun _ => 1) (C := 0) h.time (M := 0) le_rfl (fun _ => zero_lt_one)
    h.deriv (fun _ => ?_) (fun s hs => ?_) ()) (by rw [zero_mul,zero_mul])) infDist_nonneg
  · rw [error,infDist_zero_of_mem (show f 0 ∈ (Spin.Supported.space (towers (univ : Finset (Cell L H))) 0 : Set (EndD L H)) from he),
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
    error (Spin.Supported.space (towers (d.region c R)) 0) (f t) ≤
      N*V*exp ((Radius.speed V M+1)*t-(r/2)*R) := by
  have hi := h.propagate he (d.region c R)ᶜ
  rw [away,compl_compl] at hi
  refine hi.trans ((mul_le_mul_of_nonneg_left (d.mass_outside c R)
    (mul_nonneg he.nn (exp_pos _).le)).trans_eq ?_)
  rw [sub_eq_add_neg,exp_add,neg_mul]
  ring
end

section
variable {L H : ℕ} {r V M N R D δ : ℝ} {x y c : Cell L H}
  {A B K : EndD L H} {S T : Finset (Cell L H)} {d : Scale L H r V} {t : ℝ}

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
    (ht : 0 ≤ t) (A : EndD L H) :
    DrivenOn d M t (fun _ => Complex.I • K) (orbit K A) :=
  ⟨ht,hm,orbit_deriv K A,fun _ _ => imaginary hk,fun _ _ => h.imag⟩

theorem Distributed.reverse (h : Distributed d M K) (hm : 0 ≤ M) (hk : star K = K)
    (ht : t ≤ 0) (A : EndD L H) :
    DrivenOn d M (-t) (fun _ => -(Complex.I • K)) (fun s => orbit K A (-s)) := by
  refine ⟨neg_nonneg.mpr ht,hm,fun s => ?_,fun _ _ => ?_,fun _ _ => h.imag.neg⟩
  · have he := (orbit_deriv K A (-s)).scomp s (hasDerivAt_id' s).neg
    have hi (X Y : EndD L H) : adjointAction (-X) Y = -adjointAction X Y := by
      rw [action,action,neg_mul,mul_neg,neg_sub_neg,neg_sub]
    rw [hi]
    simpa only [Function.comp_def,neg_smul,one_smul] using! he
  · rw [star_neg (Complex.I • K),imaginary hk]

theorem Distributed.orbit_error (h : Distributed d M K) (hm : 0 ≤ M)
    (hk : star K = K) (ha : Series d x N A) (t R : ℝ) :
    error (Spin.Supported.space (towers (d.region x R)) 0) (orbit K A t) ≤
      N*V*exp ((Radius.speed V M+1)*|t|-(r/2)*R) := by
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht]
    exact (h.forward hm hk ht A).region (c := x) (N := N) (by rw [orbit_zero]; exact ha) R
  have he := (h.reverse hm hk ht A).region (c := x) (N := N)
    (by rw [neg_zero,orbit_zero]; exact ha) R
  rwa [neg_neg,← abs_of_nonpos ht] at he
end

end FCI.Bose.Canonical.Arc
