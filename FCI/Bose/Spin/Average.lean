module

public import FCI.Bose.Spin.Orbit

/-!
# Spin observables. A single light cone for all times in the iterated mean
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Cooling Box Screen Fock Flow Flow.Resolution MeasureTheory Metric Radius
variable {L H : ℕ} {r V M N R D δ : ℝ} {x y c : Cell L H}
  {A B K : EndC L H} {S T : Finset (Cell L H)} {d : Scale L H r V} {t : ℝ}

theorem Distributed.smoothen_error (h : Distributed d M K) (hm : 0 ≤ M)
    (hk : star K = K) (hd : 0 < δ) (ha : Series d x N A) (n : ℕ) (R : ℝ) :
    error (Supported.space (sites (d.region x R)) 0) (smoothen K δ A n) ≤
      N * V * exp ((Radius.speed V M+1)*(n*duration δ) - (r/2)*R) := by
  let S := Supported.space (sites (d.region x R)) 0
  have hs (k : ℕ) (t : ℝ) :
      error S (orbit K (smoothen K δ A k) t) ≤
        N*V*exp ((Radius.speed V M+1)*(|t| + k*duration δ) - (r/2)*R) := by
    induction k generalizing t with
    | zero =>
      rw [smoothen,Nat.cast_zero,zero_mul,add_zero]
      exact h.orbit_error hm hk ha t R
    | succ k ih =>
      rw [smoothen,orbit_mean]
      apply timeMean_error (duration_pos hd)
      intro u hu
      rw [← orbit_add]
      refine (ih (u+t)).trans ?_
      refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr (sub_le_sub ?_ le_rfl)) (mul_nonneg ha.nn d.size)
      apply mul_le_mul_of_nonneg_left _ (velocity_pos V hm).le
      rw [Nat.cast_succ,add_mul,one_mul]
      linarith only [abs_add_le u t,hu]
  simpa only [orbit_zero,abs_zero,zero_add] using hs n 0

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem self_approximation {A : BOp ι} {S : Finset ι} {ε : ℝ}  (ha : star A = A)
    (h : error (Supported.space S 0) A ≤ ε) :
    ∃ B : BOp ι, Supported S 0 B ∧ star B = B ∧ ‖A-B‖ ≤ ε := by
  obtain ⟨Y,hy,he⟩ := nearest (Supported.space S 0) A
  have hl : Supported S 0 Y := hy
  let f := fun X : BOp ι => (2:ℂ)⁻¹ • (X + star X)
  refine ⟨f Y,(hl.add (by simpa only [neg_zero] using hl.adj)).smul _,?_,?_⟩
  · rw [show f Y = _ • _ from rfl,star_smul,star_add,star_star,star_inv₀,star_ofNat,add_comm]
  have heq : A-f Y = f (A-Y) := by
    have h₁ : f A = A := by unfold f; rw [ha,← two_smul ℂ,inv_smul_smul₀ (by norm_num)]
    calc
      _ = f A - f Y := by rw [h₁]
      _ = _ := by unfold f; rw [star_sub,← smul_sub]; congr 1; abel
  rw [heq,show f (A-Y) = _ • _ from rfl,norm_smul,norm_inv,Complex.norm_ofNat]
  have hh := norm_add_le (A-Y) (star (A-Y))
  rw [norm_adj] at hh
  linarith only [hh,he,h]


end FCI.Bose.Spin
