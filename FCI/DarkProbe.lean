module

public import FCI.DarkReadout

/-!
# Testing a dark-state matrix element against a different dark space
-/

@[expose] public section
noncomputable section
open Finset
open scoped InnerProductSpace
namespace FCI.Cooling.Pulse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {p : Pulse E} {M ε m P : ℝ} {u v : E} {A B J K : Obs E}

omit [FiniteDimensional ℂ E] in
theorem far_probe (hu : ‖u‖ ≤ 1) (hj : J u = 0) (hj' : ‖J‖ ≤ M)
    (hb : ‖B‖ ≤ 1) (hab : ‖A-B‖ ≤ ε) (hk : ‖J-K‖ ≤ M*ε) (he : Commute B K) :
    ‖J (A u)‖ ≤ 3 * M * ε := by
  have hm := (norm_nonneg _).trans hj'
  have he' : J (A u) = (J*(A-B)+(J-K)*B-B*(J-K)) u := by
    rw [mul_sub,sub_mul,mul_sub,← he.eq]
    rw [show J*A-J*B+(J*B-B*K)-(B*J-B*K) = J*A-B*J by abel]
    rw [sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,hj,map_zero,sub_zero]
  rw [he']
  refine ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) hu)).trans ?_
  refine (norm_sub_le ..).trans ((add_le_add (norm_add_le ..) le_rfl).trans ?_)
  have ha := (norm_mul_le J (A-B)).trans (mul_le_mul hj' hab (norm_nonneg _) hm)
  have hi := (norm_mul_le (J-K) B).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hb).trans hk)
  have hl := (norm_mul_le B (J-K)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hb).trans hk)
  linarith only [ha,hi,hl]

def Probe (p : Pulse E) (v : E) (B : Obs E) (M ε : ℝ) :=
  ∀ i, ‖p.op i v‖ ≤ M*ε ∨ ∃ K, ‖p.op i-K‖ ≤ M*ε ∧ Commute B K

theorem Probe.rate (h : Probe p v B M ε) (hu : p.rate u = 0)
    (hn : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1)
    (hab : ‖A-B‖ ≤ ε) (hj : ∀ i, ‖p.op i‖ ≤ M) (hp : ∑ i, p.a i ≤ P) :
    ‖⟪v,p.rate (A u)⟫_ℂ‖ ≤ P * (3 * M^2 * ε) := by
  have he := (norm_nonneg _).trans hab
  rw [rate_inner]
  refine (norm_sum_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hp (by positivity)))
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (p.pos _)]
  rcases p.outcome_zero hu i with h0 | h0
  · simp only [h0,zero_mul,le_refl]
  refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm ..).trans ?_) (p.pos i)
  have hm := (norm_nonneg _).trans (hj i)
  have hi (w) (hw : ‖w‖ ≤ 1) : ‖p.op i w‖ ≤ M :=
    ((p.op i).le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _) hw).trans (hj _))
  rcases h i with hnear | ⟨K,hk,hc⟩
  · have hq := hi (A u) ((A.le_opNorm _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hn).trans ha))
    exact (mul_le_mul hnear hq (norm_nonneg _) (by positivity)).trans
      (by nlinarith only [show 0 ≤ M^2*ε by positivity])
  · exact (mul_le_mul (hi v hv) (far_probe hn h0 (hj _) hb hab hk hc)
      (norm_nonneg _) hm).trans_eq (by ring)

end FCI.Cooling.Pulse
