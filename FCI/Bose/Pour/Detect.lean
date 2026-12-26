module

public import FCI.Bose.Pour.Net
public import FCI.Bose.Pour.Errors

/-!
# Comparison with the integrated contact, with no loss from counting cells
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Pour
open Fock Box MeasureTheory
open _root_.FCI.Frame
variable {L H n m : ℕ} {θ : Twist} {z w c : ℂ} {r R : ℝ} {ψ : Space L H}
variable {x y : Cell L H} {p : Orb (Cell L H)}

variable [NeZero L] [NeZero H]

open Canonical

variable {U : Finset ℂ}

theorem Cover.contact (h : Cover U) (t : Twist) (v : Space L H) :
    spinContact t v ≤ (8*ratio)*sense U t v := by
  let w := includeSpin 0 v
  let f (x : Cell L H) (z : ℂ) := mass t w (z+pos (loc x))
  have hf (x : Cell L H) (_ : x ∈ univ) : IntegrableOn (f x) (dom L H) :=
    ((mass_cont t w).comp (continuous_id.add continuous_const)).continuousOn.integrableOn_compact
      (compact_dom ..)
  have hi : IntegrableOn (fun _ => ratio * (4*sense U t v)) (dom L H) :=
    continuous_const.continuousOn.integrableOn_compact (compact_dom ..)
  have hu : (∫ z in dom L H, ∑ x, f x z) ≤ ∫ _ in dom L H, ratio * (4*sense U t v) := by
    refine setIntegral_mono_on (integrable_finsetSum _ hf) hi (compact_dom ..).measurableSet
      fun z _ => ?_
    simp only [f,w,intensity,← mul_sum]
    exact mul_le_mul_of_nonneg_left (h.bound t v z) ratio_pos.le
  have he (x : Cell L H) : ∫ z in dom L H, f x z = ∫ z in dom L H, mass t w z :=
    tile_shift (2*L) H (mass_move t w) _
  rw [integral_finsetSum _ hf,setIntegral_const,smul_eq_mul] at hu
  simp_rw [he] at hu
  simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Fintype.card_fin,
    Cell,dom,Frame.area] at hu
  push_cast at hu
  have hLH : 0 < (L:ℝ)*H := mul_pos (Nat.cast_pos.mpr (NeZero.pos _))
    (Nat.cast_pos.mpr (NeZero.pos _))
  have hp := Real.pi_pos
  rw [← spinContact_eq 0,Canonical.contact,Canonical.weight,one_div,inv_mul_le_iff₀ hp]
  change (∫ z in dom L H, mass t w z) ≤ _
  apply le_of_mul_le_mul_left _ hLH
  unfold dom
  linarith only [hu]

def test (U : Finset ℂ) (t : Twist) (v : Space L H) := sense U t v + spinHigh t v

theorem high_nn (t : Twist) (v : Space L H) : 0 ≤ spinHigh t v := by
  rw [high_rows]
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem test_nn (t : Twist) (v : Space L H) : 0 ≤ test U t v :=
  add_nonneg (sense_nn ..) (high_nn ..)

theorem Cover.test_bound (h : Cover U) (t : Twist) (v : Space L H) :
    spinCost t v ≤ (8*ratio+1)*test U t v := by
  unfold spinCost test
  linarith only [h.contact t v,sense_nn t v U,mul_nonneg ratio_pos.le (high_nn t v)]

end FCI.Bose.Pour
