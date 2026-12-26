module

public import FCI.Bose.Inverse
public import FCI.WindingSum
public import FCI.Bose.Sample

/-!
# Exponential budgets for pairing rows in any fixed disc
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose
open Fock

open _root_.FCI.Frame
variable {L H : ℕ} {x y : ℝ} {z w u : ℂ} {i j : Site} {α β : Fin 2}

open Matrix
open Box Harmonic
variable {r R : ℝ}

def rowPrice (R : ℝ) (β : Fin 2) := ∑' i : Site, rho (wide i + point β) * exp (R^2)

theorem atom_char (t : Twist) (β : Fin 2) (w : ℂ) (i : Site) :
    character i t * atom β 0 0 i w = atom β t.1 t.2 i w := by
  simp only [character,linear_apply,atom,blochTerm,Frame.phase,mul_zero,add_zero,
    Complex.ofReal_zero,neg_zero,zero_mul,Complex.exp_zero,mul_one]
  ring

theorem period_budget (hr : r ≤ 1/16) (hw : ‖w‖ ≤ R) (β : Fin 2) :
    Budget r (rowPrice R β) (fun t => periodize β t.1 t.2 w) := by
  let c := fun i => atom β 0 0 i w
  have hu := (rho_sum.comp_injective (locate_inj β)).mul_right (exp (R^2))
  have he (i) : Harmonic.cost r c i ≤ rho (wide i + point β) * exp (R^2) := by
    refine (weighted_atom hr β i w).trans ?_
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (pow_le_pow_left₀ (norm_nonneg _) hw 2))
      (exp_pos _).le
  have hs := hu.of_nonneg_of_le (cost_nn r c) he
  refine ⟨c,⟨hs,fun t => ?_⟩,hs.tsum_le_tsum he hu⟩
  simp only [c,atom_char,periodize]
  exact (atom_sum β t.1 t.2 w).hasSum

def profile (β : Fin 2) (w : ℂ) (t : Twist) :=
  (normalizer t.1 t.2:ℂ)⁻¹ * periodize β t.1 t.2 w

structure DecayRate (r : ℝ) : Prop where
  pos : 0 < r
  cap : r ≤ 1/16
  inv : Budget r 2 (fun t => (normalizer t.1 t.2:ℂ)⁻¹)

theorem some_decay : ∃ r, DecayRate r := by
  obtain ⟨r,hr,hc,hi⟩ := inverse_normalizer
  exact ⟨r,hr,hc,hi⟩

theorem DecayRate.profile (h : DecayRate r) (R : ℝ) :
    ∃ C ≥ (0:ℝ), ∀ β w, ‖w‖ ≤ R → Budget r C (Bose.profile β w) := by
  refine ⟨∑ i, |2*rowPrice R i|,sum_nonneg fun _ _ => abs_nonneg _,fun i w hw => ?_⟩
  exact (h.inv.mul h.pos.le (period_budget h.cap hw i)).mono ((le_abs_self _).trans
    (single_le_sum (f := fun i => |2*rowPrice R i|) (fun _ _ => abs_nonneg _) (mem_univ i)))

theorem assay_centre (t : Twist) (x : Cell L H) (p : Orb (Cell L H)) (w : ℂ) :
    assay t p (w+pos (loc x)) = multiplier 0 0 (loc x) w *
      Box.entry t (profile p.2 w) x p.1 := by
  simp only [assay,translate_periodize,multiplier,chi_phase,Box.entry,profile,chi_add,
    momentum,mul_sum]
  simp only [Frame.phase,mul_zero,add_zero,Complex.ofReal_zero,neg_zero,zero_mul,Complex.exp_zero,mul_one]
  exact sum_congr rfl fun _ _ => by ring

end FCI.Bose
