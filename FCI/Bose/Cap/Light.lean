module

public import FCI.Bose.Cap.Loads
public import FCI.Bose.Cap.Far

/-!
# The finite contact system meets the required lightness bounds
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Cap
open Box MeasureTheory Canonical Hol
variable {L H K n m : ℕ} {t s : Twist} {v w : Full L H K}
variable {P : Envelope} {i j : SiteId L H} {r R : ℝ} {c : ℕ} [NeZero L] [NeZero H]

def loadCap (P : Envelope) := (pairC P + oneC P) * (2*volumeSum P.r)

theorem loadCap_nn (P : Envelope) : 0 ≤ loadCap P :=
  mul_nonneg (add_nonneg (pairC_nn P) (oneC_nn P)) (mul_nonneg (by norm_num) (volumeSum_pos _))

theorem Fit.budget (h : Fit P L H t) (G : Grid L H K t) (j : SiteId L H)
    (w : Cell L H → ℝ) (hw : ∀ i, 0 ≤ w i)
    (he : ∀ i, decay (2*P.r) i j.1 * w i ≤ decay P.r i j.1) :
    (∑ z, size (G.all z)*loadAt (G.all z) j * w (G.anchor z)) ≤ loadCap P := by
  rw [Fintype.sum_sum_type,Fintype.sum_sigma,← sum_add_distrib,loadCap]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_back P.pos j.1)
    (add_nonneg (pairC_nn _) (oneC_nn _)))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  simp only [Grid.all,Grid.anchor,Sum.elim_inl,Sum.elim_inr,Grid.pairs,add_mul]
  apply add_le_add
  · refine (sum_le_sum (fun u _ => mul_le_mul_of_nonneg_right (h.word_load (G.rule i) j u)
      (hw i.1))).trans ?_
    rw [←sum_mul,←sum_mul,(G.rule i).unit,one_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (he _) (pairC_nn _)
  refine (mul_le_mul_of_nonneg_right (h.one_load i j) (hw i.1)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (he _) (oneC_nn _)

def Grid.away (G : Grid L H K t) (R : ℝ) (z : G.Idx) (j : SiteId L H) :=
  farAt R (G.anchor z) j.1

theorem Fit.light (h : Fit P L H t) (G : Grid L H K t)
    (hc : (c:ℝ)^2*exp (-P.r*R) ≤ 1) : Light (loadCap P) c G.all (G.away R) := by
  refine ⟨loadCap_nn _,fun i => ?_,fun i => ?_⟩
  · simpa only [mul_one,localLoad] using h.budget G i (fun _ => 1) (fun _ => zero_le_one)
      (fun j => by rw [mul_one]; exact decay_mono (by linarith [P.pos]) ..)
  exact (h.budget G i (fun j => radiusLoss c (farAt R j i.1))
    (fun _ => radiusLoss_nn ..) (fun j => lossCut P.pos.le hc j i.1)).trans
    (by linarith only [loadCap_nn P])

end FCI.Bose.Cap
