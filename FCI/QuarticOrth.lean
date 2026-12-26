module

public import FCI.QuarticForm

/-!
# Exact factorial norm of the four-body transform
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.Cert

def jointFact (T : ℕ) (i : Index₂) : ℝ :=
  2^i.1 * i.1.factorial * splitFact (T-i.1) i.2

def u (d r : ℕ) : ℝ := 2^r / splitFact d r

theorem splitFact_pos (d r : ℕ) : 0 < splitFact d r := by
  unfold splitFact
  positivity

theorem u_pos (d r : ℕ) : 0 < u d r :=
  div_pos (by positivity) (splitFact_pos ..)

theorem jointFact_pos (T : ℕ) (i : Index₂) : 0 < jointFact T i := by
  unfold jointFact
  exact mul_pos (by positivity) (splitFact_pos ..)

theorem rot_strip {T d e r s p : ℕ} (hp : p ≤ T) :
    ∑ j ∈ range (T-p+1), jointFact T ⟨p,j⟩ * rot T d r p j * rot T e s p j =
      if r=s ∧ p+r ≤ T then
        2^T * (r.factorial:ℝ) * (splitFact (T-r) p *
          delta (T-r) (d-r) p * delta (T-r) (e-r) p)
      else 0 := by
  by_cases hr : p+r ≤ T
  · by_cases hs : p+s ≤ T
    · simp only [rot,hr,hs,jointFact,and_true,ite_true]
      trans (2^p * (p.factorial:ℝ) * delta (T-r) (d-r) p * delta (T-s) (e-s) p) *
        ∑ j ∈ range (T-p+1), splitFact (T-p) j * delta (T-p) r j * delta (T-p) s j
      · rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
      rw [delta_orth (by omega) (by omega)]
      split
      · subst s
        rw [show (2:ℝ)^T = 2^p*2^(T-p) by rw [← pow_add,Nat.add_sub_of_le hp]]
        simp only [splitFact,show T-p-r = T-r-p by omega]
        ring
      · ring
    · have hn : r ≠ s := by omega
      simp [rot,hs,hn]
  · simp [rot,hr]

theorem rot_orth {T d e r s : ℕ} (hr : r ≤ d) (hd : d ≤ T) (hs : s ≤ e) (he : e ≤ T) :
    ∑ i ∈ orders T, jointFact T i * rot T d r i.1 i.2 * rot T e s i.1 i.2 =
      if d=e ∧ r=s then 4^T * ((T-d).factorial:ℝ) / u d r else 0 := by
  rw [orders_sum]
  trans ∑ p ∈ range (T+1),
    if r=s ∧ p+r ≤ T then
      2^T * (r.factorial:ℝ) * (splitFact (T-r) p *
        delta (T-r) (d-r) p * delta (T-r) (e-r) p)
    else 0
  · exact sum_congr rfl fun p hp => rot_strip (Nat.le_of_lt_succ (mem_range.mp hp))
  by_cases hv : r=s
  · subst s
    simp only [true_and,and_true]
    rw [← sum_subset (range_mono (show T-r+1 ≤ T+1 by omega)) (by
      intro p _ hn
      exact ite_eq_right (by simp only [mem_range] at hn; omega))]
    trans 2^T * (r.factorial:ℝ) * ∑ p ∈ range (T-r+1),
      splitFact (T-r) p * delta (T-r) (d-r) p * delta (T-r) (e-r) p
    · rw [mul_sum]
      refine sum_congr rfl fun p hp => ite_eq_left ?_
      simp only [mem_range] at hp
      omega
    rw [delta_orth (by omega) (by omega)]
    by_cases h : d=e
    · subst e
      simp only [ite_true,u,splitFact,show T-r-(d-r) = T-d by omega]
      have h₂ : (2:ℝ)^(T-r) * 2^r = 2^T := by rw [← pow_add,Nat.sub_add_cancel (by omega)]
      have h₄ : (4:ℝ)^T = 2^T * 2^T := by rw [← mul_pow]; norm_num
      rw [h₄,(eq_div_iff (by positivity : (2:ℝ)^r ≠ 0)).mpr h₂]
      field_simp
    · simp [h,show d-r ≠ e-r by omega]
  · simp [hv]

theorem rot_trace {T d r s : ℕ} (hr : r ≤ d) (hs : s ≤ d) (hd : d ≤ T) :
    ∑ i ∈ orders T, jointFact T i * rot T d r i.1 i.2 * rot T d s i.1 i.2 =
      if r=s then 4^T * ((T-d).factorial:ℝ) / u d r else 0 := by
  simpa using rot_orth hr hd hs hd

end FCI.Cert
