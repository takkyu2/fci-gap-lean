module

public import FCI.SectorProjection

/-!
# The exponentially small global correction has the required local tail
-/

@[expose] public section
noncomputable section
open Finset Real
namespace FCI.Box
open Fock Cooling Screen
variable {L H n N : ℕ} {t : Twist} {V : Submodule ℂ (Space L H)}
  {p : Pulse (Space L H)} {A : EndC L H} {v : Space L H} {a c γ : ℝ}
variable [NeZero L] [NeZero H] {x : Cell L H} {l m ν M ε : ℝ} {P : LocalRates}

theorem sep_diam (x y : Cell L H) : sep x y ≤ 2*(L+(H:ℝ)) := by
  refine (sep_le (cellOf_loc (y-x))).trans ((norm_radius _).trans ?_)
  have h (z : Cell L H) : Harmonic.radius (loc z) ≤ L + H := by
    simp only [Harmonic.radius,loc,Int.natAbs_natCast]
    exact Nat.add_le_add z.1.isLt.le z.2.isLt.le
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h (y-x)) (by norm_num)

theorem sites_cover (x : Cell L H) {R : ℝ} (h : 2*(L+(H:ℝ)) ≤ R) :
    sites (inside x R) = univ := by
  ext i
  exact iff_of_true (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,(sep_diam ..).trans h⟩,
    mem_univ _⟩) (mem_univ _)

theorem SqrtTail.tiny {d : ℤ} (hν : 0 < ν) (hl : 1 ≤ l) (hM : 0 ≤ M)
    (ha : Supported univ d A) (he : ‖A‖ ≤ M*attenuation ν (√(2*(L+(H:ℝ))))) (x : Cell L H) :
    SqrtTail x d ν l M A := by
  refine ⟨hν,hl,he.trans (mul_le_of_le_one_right hM
    (attenuation_le hν.le (sqrt_nonneg _))),fun z hz => ?_⟩
  by_cases hh : 2*(L+(H:ℝ)) ≤ z^2
  · refine ⟨A,by rw [sites_cover x hh]; exact ha,?_⟩
    rw [sub_self,norm_zero]
    exact mul_nonneg hM (attenuation_pos ..).le
  · refine ⟨0,.zero _ _,?_⟩
    rw [sub_zero]
    have hu := sqrt_le_sqrt (le_of_not_ge hh)
    rw [sqrt_sq (by linarith)] at hu
    exact he.trans (mul_le_mul_of_nonneg_left (attenuation_mono hν.le (by linarith)) hM)

theorem Blind.correction (h : Blind (ground L H t N) m ε) (he : 0 ≤ ε)
    (hε : ε ≤ attenuation ν (√(2*(L+(H:ℝ))))) (hν : 0 < ν)
    (hl : 1 ≤ l) (hm : l^2 ≤ m) (ha : Supported (sites (inside x (l^2))) 0 A) (hM : ‖A‖ ≤ M) :
    SqrtTail x 0 ν l (2*M) (centeredPart (ground L H t N) A) := by
  have hp := (norm_nonneg _).trans hM
  refine SqrtTail.tiny hν hl (by positivity) (centered_supported ha.conserves N t) ?_ x
  refine (h.operator he (ha.mono (sites_mono (inside_mono hm x))).mem).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hM (by norm_num)) hε he (by positivity)

end FCI.Box
