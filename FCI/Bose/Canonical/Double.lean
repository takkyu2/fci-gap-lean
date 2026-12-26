module

public import FCI.Bose.Canonical.Unfold

/-!
# Recovery of a full contact from the coherent double contraction
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Twist} {x y z u : ℂ}
variable {v : Full L H K}
open JetSeries Radial

variable [NeZero L] [NeZero H] (t : Twist) (v : Full L H K)

theorem unfold_pair (x : ℂ) :
    ∫ y in dom L H, overlap (basis L H t) (removed t v) (x,y) =
      (∫ y, remainder t v x y) + (π:ℂ) * mass t v x := by
  have hi := (remainder_bound t v (Nat.zero_le L) (Nat.zero_le H)).row_int x
  have he : ∀ y, remainder t v x y + direct t v x y = first t v x y := fun y => sub_add_cancel ..
  have hi' : Integrable (first t v x) :=
    (hi.add (direct_int t v x)).congr (Eventually.of_forall he)
  rw [dom,fold_plane (2*L) H hi' (first_sum t v x),← reproduce t v x,
    ← integral_add hi (direct_int t v x)]
  simp only [he]

theorem pairCost_formula :
    pairCost t v = contact t v + weight^2 *
      (∫ x in dom L H, ∫ y, remainder t v x y).re := by
  have hi := (remainder_bound t v (Nat.zero_le L) (Nat.zero_le H)).mixed_int
  have hj : IntegrableOn (fun x => (π:ℂ) * (mass t v x:ℂ)) (dom L H) :=
    (mass_int t v).ofReal.const_mul _
  rw [pairCost,bracket,setIntegral_prod _ ((overlap_cont (basis_cont L H t)
    (removed_cont t v)).continuousOn.integrableOn_compact ((compact_dom L H).prod (compact_dom L H)))]
  simp_rw [unfold_pair]
  erw [integral_add hi hj,integral_const_mul,integral_complex_ofReal,Complex.add_re,
    Complex.re_ofReal_mul,Complex.ofReal_re]
  simp only [Complex.ofReal_re]
  unfold contact weight mass dom
  field_simp
  ring

theorem pairCost_error (hl : m ≤ L) (hh : m ≤ H) :
    |pairCost t v - contact t v| ≤ 8 * windingError (m/2) 0 0 * contact t v := by
  rw [pairCost_formula,add_sub_cancel_left,abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _ |>.trans
    (remainder_bound t v hl hh).total) (sq_nonneg _)).trans_eq (by
      unfold contact weight mass dom
      field_simp)

theorem pairCost_lower :
    ∃ m₀ : ℕ, ∀ L H : ℕ, ∀ [NeZero L] [NeZero H], m₀ ≤ L → m₀ ≤ H →
      ∀ K : ℕ, ∀ t : Twist, ∀ v : Full L H K, 999/1000 * contact t v ≤ pairCost t v := by
  obtain ⟨m₀,h₀⟩ := eventually_atTop.mp ((vanishing 0 0).eventually_lt_const
    (show (0:ℝ) < 1/8000 by norm_num))
  refine ⟨m₀,fun L H _ _ hl hh K t v => ?_⟩
  have h := (abs_le.mp (pairCost_error t v hl hh)).1
  linarith only [h,mul_le_mul_of_nonneg_right (h₀ m₀ le_rfl).le (contact_nn t v)]

end FCI.Bose.Canonical
