module

public import FCI.SingleImage

/-!
# Exact plane formula, including the angular derivative
-/

@[expose] public section
noncomputable section
open Real MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open _root_.FCI.Frame Radial JetSeries

variable {L H : ℕ} (t : Deformation) (v : Space L H)

theorem singlePlane_factor (x y : ℂ) :
    singlePlane t v x y = carrier x y *
      (⟪dressed L H t y 1 (bn t v x) + conj (y-x) • dressed L H t y 0 (bn t v x),
        dressed L H t x 1 (bn t v y) - conj (y-x) • dressed L H t x 0 (bn t v y)⟫_ℂ +
       ⟪dressed L H t y 0 (bn t v x),dressed L H t x 0 (bn t v y)⟫_ℂ) := by
  simp only [singlePlane,exchangeImage,coeff_base,coeff_01,coeff_11,pow_zero,pow_one,
    Nat.sub_zero,Nat.sub_self,exchange,inner_add_left,inner_sub_right,inner_smul_left,
    inner_smul_right,starRingEnd_self_apply,← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  ring

variable [NeZero L] [NeZero H]

theorem singlePlane_int (x : ℂ) : Integrable (singlePlane t v x) := by
  have h (n k : ℕ) (hn : n ≤ 1) (hk : k ≤ 1) := (exchange_dom t v n k hn hk).row_int x
  exact (((h 0 0 (by decide) (by decide)).sub (h 1 0 le_rfl (by decide))).sub
    (h 0 1 (by decide) le_rfl)).add (h 1 1 le_rfl le_rfl)

theorem singlePlane_joint :
    Integrable (fun p : ℂ × ℂ => singlePlane t v p.1 (p.1+p.2)) ((area L H).prod volume) := by
  have h (n k : ℕ) (hn : n ≤ 1) (hk : k ≤ 1) := (exchange_dom t v n k hn hk).uncurry_int
  exact (((h 0 0 (by decide) (by decide)).sub (h 1 0 le_rfl (by decide))).sub
    (h 0 1 (by decide) le_rfl)).add (h 1 1 le_rfl le_rfl)

theorem singleCost_plane :
    singleCost t v = -((pairWeight:ℂ)^2 *
      ∫ u, ∫ x in tile L H 0, singlePlane t v x (x+u)).re := by
  have h (x : ℂ) : ∫ y in tile L H 0, crossKernel t v (x,y) =
      ∫ u, singlePlane t v x (x+u) := by
    rw [fold_plane L H (singlePlane_int t v x) (singlePlane_sum t v x),
      integral_add_left_eq_self]
  simp_rw [singleCost_iter,h]
  rw [integral_integral_swap (f := fun x u => singlePlane t v x (x+u)) (singlePlane_joint t v)]

def averagedSingle (u : ℂ) := ∫ x in tile L H 0, singlePlane t v x (x+u)

theorem averagedSingle_int : Integrable (averagedSingle t v) :=
  (singlePlane_joint t v).integral_prod_right

theorem averagedSingle_cont : Continuous (averagedSingle t v) := by
  apply continuous_parametric_integral_of_continuous (f := fun u x => singlePlane t v x (x+u))
    _ (compact_tile L H 0)
  have h (n k : ℕ) (hn : n ≤ 1) (hk : k ≤ 1) :
      Continuous (fun p : ℂ × ℂ => exchangeImage t v n k p.2 (p.2+p.1)) :=
    (exchange_dom t v n k hn hk).cont.comp (f := fun p : ℂ × ℂ => (p.2,p.2+p.1))
      (continuous_snd.prodMk (continuous_snd.add continuous_fst))
  exact (((h 0 0 (by decide) (by decide)).sub (h 1 0 le_rfl (by decide))).sub
    (h 0 1 (by decide) le_rfl)).add (h 1 1 le_rfl le_rfl)

end FCI.Box
