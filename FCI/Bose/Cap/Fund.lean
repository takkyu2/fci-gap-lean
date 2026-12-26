module

public import FCI.Bose.Cap.Separated

/-!
# Choosing the onsite capacity before either side of the torus
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Cap
open Box MeasureTheory Canonical Hol
variable {L H K n m : ℕ} {t s : Twist} {v w : Full L H K}

def margin := 1000*(sampleCost+1)

structure Funded (T a : ℝ) (c : ℕ) : Prop extends Cut a c where
  limit : (totalError T+1)*tax a*margin ≤ 1/100

variable {a T : ℝ} {c : ℕ}

theorem margin_floor : 1000 ≤ margin := by unfold margin; linarith [sample_pos]

theorem error_nn (h : 0 ≤ T) : 0 ≤ totalError T := by unfold totalError; positivity

theorem choose_fund (T : ℝ) : ∃ a : ℝ, ∃ c : ℕ, Funded T a c := by
  obtain ⟨u,hu⟩ := exists_nat_gt (max 2 (100*(totalError T+1)*2^40*margin))
  have he := (le_max_left ..).trans hu.le
  have hg := (le_max_right ..).trans hu.le
  refine ⟨u,u^5,⟨⟨he,by simp⟩,?_⟩⟩
  have hp : 0 < (u:ℝ)^2 := by nlinarith
  rw [tax,← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ hp]
  linarith only [hg,show (u:ℝ) ≤ (u:ℝ)^2 by nlinarith]

theorem tolls_nn (a : ℝ) (v : Full L H K) : 0 ≤ tolls a v := sum_nonneg fun _ _ => sq_nonneg _

theorem due_le [NeZero L] [NeZero H] (t : Twist) (a : ℝ) (hv : Below n v) (hk : n < K) :
    due a v ≤ margin*(cost t v + pairCount (upper L H t) v + tolls a v) := by
  rw [due_eq,cost,margin]
  have hp := pairCount_nn (upper L H t) v
  have hq := countQ_nn (upper L H t) v
  have hs := tolls_nn a v
  linarith only [crowding t hv hk,contact_nn t v,hs,
    mul_nonneg sample_pos.le (add_nonneg (add_nonneg hp hq) hs)]

theorem Funded.absorb [NeZero L] [NeZero H] (h : Funded T a c) (ht : 0 ≤ T)
    (t : Twist) (hv : Below n v) (hk : n < K) :
    totalError T*tax a*due a v + ip v (deterrent K a v) ≤
      1/100*(cost t v + pairCount (upper L H t) v + tolls a v) := by
  have hm := error_nn ht
  have he := tax_nn a
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h.limit
    (add_nonneg (add_nonneg (cost_nn t v) (pairCount_nn ..)) (tolls_nn ..)))
  rw [mul_assoc ((totalError T+1)*tax a)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (due_le t a hv hk) (by positivity))
  linarith only [deterrent_le h.large v]

end FCI.Bose.Cap
