module

public import FCI.JetGram

/-!
# Finite matrix comparison uniform in the row, cell and twist
-/

@[expose] public section
noncomputable section
open Finset Real Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open Hol

def JetSlack (m : ℕ) (ε : ℝ) := ∀ i ≤ 9, ∀ j ≤ 9, windingError m i j ≤ ε/10

theorem jet_slack {ε : ℝ} (he : 0 < ε) : ∀ᶠ m in atTop, JetSlack m ε := by
  have hi : ∀ᶠ m in atTop, ∀ i ∈ range 10, ∀ j ∈ range 10, windingError m i j ≤ ε/10 := by
    rw [eventually_all_finset]
    intro i _
    rw [eventually_all_finset]
    intro j _
    exact (windingError_zero i j).eventually (ge_mem_nhds (by positivity))
  exact hi.mono fun _ h i hi j hj =>
    h i (mem_range.mpr (Nat.lt_succ_of_le hi)) j (mem_range.mpr (Nat.lt_succ_of_le hj))

variable {ι α E : Type*} [Fintype ι] [Fintype α]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem ip_bound (v w : E) {a b : ℂ} {δ : ℝ} (h : ‖a-b‖ ≤ δ) :
    ip v (a • w) ≤ ip v (b • w) + δ/2*(‖v‖^2+‖w‖^2) := by
  rw [add_comm,← sub_le_iff_le_add,ip,ip,← Complex.sub_re,← inner_sub_right,← sub_smul]
  refine le_trans (Complex.re_le_norm _) ((norm_inner_le_norm _ _).trans ?_)
  rw [norm_smul]
  have := norm_nonneg (a-b)
  have hh := mul_le_mul_of_nonneg_right h (mul_nonneg (norm_nonneg v) (norm_nonneg w))
  linarith only [hh,mul_nonneg (this.trans h) (sq_nonneg (‖v‖-‖w‖))]

theorem small_gram (a : ι → α → ℂ) (n : ι → ℕ) (hn : Function.Injective n)
    (w : ι → E) {ε : ℝ} (he : 0 ≤ ε) (hc : Fintype.card ι ≤ 10)
    (ha : ∀ i j, ‖(∑ k, a i k * conj (a j k)) - approxJet (n i) (n j)‖ ≤ ε/10) :
    gramCost a w ≤ ∑ i, (((n i).factorial:ℝ)⁻¹+ε)*‖w i‖^2 := by
  refine le_trans (sum_le_sum (fun i _ => sum_le_sum fun j _ => ip_bound (w i) (w j) (ha i j))) ?_
  have hd (i : ι) : (∑ j, ip (w i) (approxJet (n i) (n j) • w j)) =
      ((n i).factorial:ℝ)⁻¹ * ‖w i‖^2 := by
    rw [sum_eq_single i]
    · rw [approxJet,ite_eq_left rfl,← Complex.ofReal_natCast,← Complex.ofReal_inv,ip_right,ip_self]
    · intro j _ hj
      simp [approxJet,hn.ne (Ne.symm hj),ip]
    · simp
  simp only [sum_add_distrib,hd,← mul_sum,sum_const,card_univ,nsmul_eq_mul,add_mul]
  have h : (Fintype.card ι:ℝ) ≤ 10 := by exact_mod_cast hc
  have hh : 0 ≤ ∑ i, ‖w i‖^2 := sum_nonneg fun _ _ => sq_nonneg _
  linarith only [mul_le_mul_of_nonneg_right h (mul_nonneg he hh)]

variable {L H m : ℕ} [NeZero L] [NeZero H] (t : Deformation)

theorem uJet_gram (hl : m ≤ L) (hh : m ≤ H) {ε : ℝ} (he : 0 ≤ ε)
    (hm : JetSlack m ε) (x : ℂ)
    (n : ι → ℕ) (hn : Function.Injective n) (hb : ∀ i, n i ≤ 9)
    (hc : Fintype.card ι ≤ 10) (w : ι → Space L H) :
    gramCost (fun i (k : Index L H) => (atten t k:ℂ) * jetEntry t x (n i) k) w ≤
      ∑ i, (((n i).factorial:ℝ)⁻¹+ε)*‖w i‖^2 := by
  refine (gramCost_le (fun i (k : Index L H) => jetEntry t x (n i) k)
    (atten t) (fun k => (atten_sq t k).2) w).trans (small_gram _ n hn w he hc ?_)
  exact fun i j => (jetEntry_error t hl hh x _ _).trans (hm _ (hb i) _ (hb j))

end FCI.Box
