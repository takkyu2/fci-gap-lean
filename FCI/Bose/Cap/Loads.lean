module

public import FCI.Bose.Cap.Rows

/-!
# Uniform site loads before summing over the centers
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Cap
open Box MeasureTheory Canonical Hol
variable {L H K n m : ℕ} {t s : Twist} {v w : Full L H K}
variable {P : Envelope} {i j : SiteId L H} {r R : ℝ} {c : ℕ} [NeZero L] [NeZero H]

def oneC (P : Envelope) := P.M * P.C
def pairC (P : Envelope) := P.M^2 * (2*P.M*P.C)

theorem oneC_nn (P : Envelope) : 0 ≤ oneC P := mul_nonneg P.Mpos.le P.Cpos.le
theorem pairC_nn (P : Envelope) : 0 ≤ pairC P := by
  have := P.Cpos
  have := P.Mpos
  unfold pairC
  positivity

theorem Fit.one_load (h : Fit P L H t) (i j : SiteId L H) :
    size (oneWord (upper L H t i))*loadAt (oneWord (upper L H t i)) j ≤
      oneC P * decay (2*P.r) i.1 j.1 := by
  rw [size_one,load_one,oneC,mul_assoc]
  exact mul_le_mul (P.rooted_sum (h.one i)) (h.one i j) (norm_nonneg _) P.Mpos.le

theorem Fit.pair_size (h : Fit P L H t) (i : SiteId L H) {z : ℂ} (hz : z ∈ Canonical.patch) :
    size (twoWord (Canonical.probe L H t (atTile i z))) ≤ P.M^2 :=
  (size_two ..).trans (pow_le_pow_left₀ (sum_nonneg fun _ _ => norm_nonneg _)
    (P.rooted_sum (h.two i z hz)) _)

theorem Fit.pair_load (h : Fit P L H t) (i j : SiteId L H) {z : ℂ} (hz : z ∈ Canonical.patch) :
    let X := twoWord (Canonical.probe L H t (atTile i z))
    size X*loadAt X j ≤ pairC P * decay (2*P.r) i.1 j.1 := by
  dsimp only
  rw [pairC,mul_assoc,mul_assoc (2*P.M)]
  refine mul_le_mul (h.pair_size i hz) ((load_two ..).trans ?_) (load_nn ..) (sq_nonneg _)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (P.rooted_sum (h.two i z hz)) (by norm_num))
    (h.two i z hz j) (norm_nonneg _) (mul_nonneg (by norm_num) P.Mpos.le)

theorem Fit.word_load (h : Fit P L H t) (p : Rule K t i) (j : SiteId L H) (u : p.I) :
    size (p.word u)*loadAt (p.word u) j ≤ p.price u * (pairC P * decay (2*P.r) i.1 j.1) := by
  rw [Rule.word,size_scale,load_scale, mul_mul_mul_comm,←sq,p.amp_sq]
  exact mul_le_mul_of_nonneg_left (h.pair_load i j (p.inside u)) (p.price_nn u)

end FCI.Bose.Cap
