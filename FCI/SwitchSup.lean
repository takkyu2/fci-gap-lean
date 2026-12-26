module

public import FCI.SwitchWeight
public import FCI.SwitchSolve

/-!
# From local growth to a volume-independent bound on the resolvent remainder
-/

@[expose] public section
noncomputable section
open Real Finset Module MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Switch
open Cooling Level Flow Flow.Resolution Filtering


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {A B H K U : Obs E} {s t c a b M ε η δ : ℝ}
    {V W : Submodule ℂ E} {u v : E}

variable {α β ω γ ξ : ℝ} {X Y Z P Q : Obs E}

variable (w : Window (δ/2)) (g : Gap V H c ε δ)

variable {κ C : ℝ}

def peak (κ : ℝ) (H A B : Obs E) :=
  ⨆ t : ℝ, ‖bracket A (orbit H B t)‖ / exp (κ*√|t|)

omit [FiniteDimensional ℂ E] in
theorem Growth.peak_le (h : Growth κ H A B C) : peak κ H A B ≤ C :=
  ciSup_le fun s => (div_le_iff₀ (exp_pos _)).mpr (h s)

theorem at_peak (hk : 0 ≤ κ) (hh : star H = H) (A B : Obs E) :
    Growth κ H A B (peak κ H A B) := by
  let f := fun t : ℝ => ‖bracket A (orbit H B t)‖ / exp (κ*√|t|)
  have hu : BddAbove (Set.range f) := by
    refine ⟨2*‖A‖*‖B‖,?_⟩
    rintro _ ⟨s,rfl⟩
    exact (div_le_iff₀ (exp_pos _)).mpr ((bracket_norm ..).trans
      ((mul_le_mul_of_nonneg_left (orbit_norm hh _ _) (by positivity)).trans
        (le_mul_of_one_le_right (by positivity) (one_le_exp_iff.mpr (by positivity)))))
  intro t
  exact (div_le_iff₀ (exp_pos _)).mp (le_ciSup hu t)

omit [FiniteDimensional ℂ E] in
theorem Growth.subtract (h : Growth κ H A B C) (h' : Growth κ H A X b) (η : ℝ) :
    Growth κ H A (B - η^2 • X) (C + η^2*b) := by
  intro t
  rw [← measureAt_apply,map_sub,← Complex.coe_smul,map_smul,Complex.coe_smul]
  apply (norm_sub_le ..).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),measureAt_apply,
    measureAt_apply,add_mul,mul_assoc (η^2)]
  exact add_le_add (h t) (mul_le_mul_of_nonneg_left (h' t) (sq_nonneg _))

theorem solved_growth (hh : star H = H) (he : 0 < η) (hs : η ≤ small w)
    (h : Growth w.κ H A B C) (hx : Solves w H B X η) :
    Growth w.κ H A X (2*(C*w.mass^2)) := by
  have hp := at_peak w.pos.le hh A X
  have ht := ((h.twice w hh).subtract (hp.twice w hh) η).peak_le
  rw [← hx.expand w hh] at ht
  have hu := absorb_half hp.nonneg (small_rate w he hs)
    (ht.trans_eq (by ring : _ = C*w.mass^2+η^2*w.mass^2*peak w.κ H A X))
  exact fun t => (hp t).trans (mul_le_mul_of_nonneg_right hu (exp_pos _).le)

theorem remainder_bound (hh : star H = H) (he : 0 < η) (hs : η ≤ small w)
    (h : Growth w.κ H A B C) (hx : Solves w H B X η) :
    ‖bracket A (square w H X)‖ ≤ 2*C*w.mass^4 := by
  have hi := (solved_growth w hh he hs h hx).twice w hh 0
  rw [orbit_zero,abs_zero,sqrt_zero,mul_zero,exp_zero,mul_one] at hi
  exact hi.trans_eq (by ring)

end FCI.Switch
