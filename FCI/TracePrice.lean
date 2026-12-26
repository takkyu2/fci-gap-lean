module

public import FCI.FourTrace

/-!
# Cost of the diagonal allowance in the four-body certificate
-/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory Filter Topology
namespace FCI.Box
open Hol
open Cert (orders dim jointFact splitFact Index₂)

def FourSlack (m : ℕ) := ∀ j ≤ 26, windingError m j j ≤ 1/1000

theorem four_slack : ∀ᶠ m in atTop, FourSlack m := by
  have h : ∀ᶠ m in atTop, ∀ j ∈ range 27, windingError m j j ≤ 1/1000 := by
    rw [eventually_all_finset]
    exact fun j _ => (windingError_zero j j).eventually (ge_mem_nhds (by norm_num))
  exact h.mono fun _ hm j hj => hm j (mem_range.mpr (Nat.lt_succ_of_le hj))

variable {L H m : ℕ} [NeZero L] [NeZero H] (t : Deformation) (v : Space L H)

theorem line_toll (hl : m ≤ L) (hh : m ≤ H) (hm : FourSlack m) (x : ℂ)
    {j : ℕ} (hj : j ≤ 26) :
    (j.factorial:ℝ) * ‖uJet L H t x j v‖^2 ≤ 1001/1000 * ‖v‖^2 := by
  have h := dressed_norm t hl hh x j v
  rw [uJet,LinearMap.smul_apply,norm_smul,norm_inv,Complex.norm_natCast,mul_pow]
  have hf : (1:ℝ) ≤ j.factorial := by exact_mod_cast Nat.factorial_pos j
  have he : (j.factorial:ℝ) + windingError m j j ≤ 1001/1000 * j.factorial := by
    linarith only [hf,hm j hj]
  have h' := h.trans (mul_le_mul_of_nonneg_right he (sq_nonneg _))
  have hpos : 0 < (j.factorial:ℝ) := by positivity
  rw [show (j.factorial:ℝ) * (((j.factorial:ℝ)⁻¹)^2 * ‖dressed L H t x j v‖^2) =
      ‖dressed L H t x j v‖^2 / j.factorial by field_simp,div_le_iff₀ hpos]
  exact h'.trans_eq (by ring)

theorem two_toll (hl : m ≤ L) (hh : m ≤ H) (hm : FourSlack m) (x : ℂ)
    {p j k : ℕ} (hj : j ≤ 26) (hk : k ≤ 26) :
    (j.factorial:ℝ) * k.factorial * ‖fourJet t v p j k x‖^2 ≤
      (1001/1000)^2 * ‖vJet t v p x‖^2 := by
  have ha := line_toll t (vJet t v p x) hl hh hm x hj
  have hb := line_toll t (triJet t v p j x) hl hh hm x hk
  rw [fourJet,mul_assoc]
  refine (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)).trans ?_
  rw [mul_left_comm,sq (1001/1000:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left ha (by norm_num)

theorem colGram_bound (hl : m ≤ L) (hh : m ≤ H) (hm : FourSlack m)
    {i : Index₂} (hi : i ∈ orders 26) :
    jointFact 26 i * colGram t v 26 i i ≤ (1001/1000)^2 * mContact t v := by
  obtain ⟨p,j⟩ := i
  let k := 26-p-j
  have hp : p+j ≤ 26 := Cert.orders_mem.mp hi
  have hu := patch_int L H (f := fun x => ‖fourJet t v p j k x‖^2) ((fourJet_cont ..).norm.pow 2)
  have hv := patch_int L H (f := fun x => ‖vJet t v p x‖^2) ((vJet_cont ..).norm.pow 2)
  have hb := integral_mono (hu.const_mul ((j.factorial:ℝ) * k.factorial))
    (hv.const_mul ((1001/1000:ℝ)^2)) (fun x => two_toll t v hl hh hm x
      (by omega : j ≤ 26) (Nat.sub_le _ _ |>.trans (Nat.sub_le _ _) : k ≤ 26))
  rw [integral_const_mul,integral_const_mul,patch_norm L H (fourJet_cont t v p j k),
    patch_norm L H (vJet_cont t v p)] at hb
  have hc : 0 < pairWeight := by unfold pairWeight; positivity
  have h := mul_le_mul_of_nonneg_left hb (mul_nonneg
    (by positivity : 0 ≤ (2:ℝ)^p * p.factorial) hc.le)
  have he := vJet_mass t v p
  rw [eq_div_iff (by positivity)] at he
  simp only [jointFact,splitFact,colGram,ip_self,fourColumn]
  unfold k at h
  linarith only [h,he]

theorem fourTrace_bound (hl : m ≤ L) (hh : m ≤ H) (hm : FourSlack m) :
    fourTrace t v 26 ≤ 365 * mContact t v := by
  rw [trace_unequal]
  refine le_trans (sum_le_sum (s := unequal 26) fun i hi =>
    colGram_bound t v hl hh hm (mem_filter.mp hi).1) ?_
  rw [sum_const,unequal_count,nsmul_eq_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num) (mContact_nonneg ..)

end FCI.Box
