module

public import FCI.BoostTail

/-!
# An extensive fourth moment from a high signed signal
-/

@[expose] public section
noncomputable section
open Finset Real Filter
namespace FCI.Box
open Fock Cooling Signal

variable {L H : ℕ} [NeZero L] [NeZero H] {V W : Submodule ℂ (Space L H)}
  {ν l R δ : ℝ} {s : Finset (Cell L H)} {X : Cell L H → EndC L H} {v : Space L H}

theorem boost_iterations (hν : 0 < ν) (q : ℕ) :
    ∃ n : ℕ, ∀ l : ℝ, 1 ≤ l → (8/9)^n*(l+n*boostStep ν)^q ≤ l^q/4 := by
  have hs := boostStep_pos hν
  obtain ⟨a,ha⟩ := eventually_atTop.1 (Mesh.poly_exp (4*(1+boostStep ν)^q) q
    (log_pos (by norm_num : (1:ℝ)<9/8)))
  obtain ⟨n,hn⟩ := exists_nat_gt (max a 1)
  have h := ha n (le_trans (le_max_left ..) hn.le)
  have hn1 : 1 ≤ (n:ℝ) := (le_max_right ..).trans hn.le
  rw [mul_comm (log _),exp_nat_mul,exp_log (by norm_num : (0:ℝ)<9/8)] at h
  refine ⟨n,fun l hl => ?_⟩
  have he : l+n*boostStep ν ≤ (1+boostStep ν)*n*l := by
    linarith only [le_mul_of_one_le_left (by positivity : (0:ℝ) ≤ l) hn1,
      le_mul_of_one_le_right (show 0 ≤ n*boostStep ν by positivity) hl]
  have hc := pow_le_pow_left₀ (by positivity) he q
  rw [mul_pow,mul_pow] at hc
  rw [show (8/9:ℝ) = (9/8:ℝ)⁻¹ by norm_num,inv_pow,inv_mul_le_iff₀ (by positivity)]
  linarith only [hc,mul_le_mul_of_nonneg_right h (pow_nonneg (show (0:ℝ) ≤ l by positivity) q)]

theorem Detects.second (h : Detects V W ν l 1 s X) (hl : 1 ≤ l)
    (hw : v ∈ W) (hn : ‖v‖ = 1) (q : ℕ) :
    ∑ x ∈ s, ‖X x v‖^2 ≤ 3*l^q*demand V W ν q := by
  have he : Detects V W ν l 3 s (fun x => X x * X x) := by
    intro x hx
    simpa only [mul_one] using (h x hx).square
  exact (sum_congr rfl fun x hx => ((h x hx).square_val v).symm).trans_le
    (he.sum hl (by norm_num) hw hn q)

variable {q : ℕ}

theorem strong_score (hν : 0 < ν) (q : ℕ) :
    ∃ δ ∈ Set.Ioc (0:ℝ) 1, ∀ {L H : ℕ} [NeZero L] [NeZero H]
      {V W : Submodule ℂ (Space L H)} {s : Finset (Cell L H)}
      {X : Cell L H → EndC L H} {v : Space L H} {l : ℝ},
      Detects V W ν l 1 s X → 1 ≤ l → v ∈ W → ‖v‖ = 1 →
      demand V W ν q*l^q/2 < ∑ x ∈ s, Cooling.val (X x) v →
      δ * demand V W ν q*l^q ≤ Signal.score X s δ v := by
  obtain ⟨n,ha⟩ := boost_iterations hν q
  let δ : ℝ := (16*16^n)⁻¹
  have hp : 0 < δ := by unfold δ; positivity
  refine ⟨δ,⟨hp,inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le
    (by norm_num) (one_le_pow₀ (by norm_num)))⟩,?_⟩
  intro L H _ _ V W s X v l h hl hw hn hb
  have hf := h.fourth hν hl hw hn q n
  have hd := (demand_bounds V W ν q).1
  have hu := mul_le_mul_of_nonneg_right (ha l hl) hd
  have hg : 4*δ*demand V W ν q*l^q ≤ ∑ x ∈ s, ‖X x (X x v)‖^2 := by
    unfold δ
    field_simp
    linarith only [hu,hb,hf]
  rw [Signal.score,sum_add_distrib,sum_sub_distrib,← mul_sum]
  refine le_add_of_le_of_nonneg ?_ (sum_nonneg (fun _ _ => by positivity))
  linarith only [hg,mul_le_mul_of_nonneg_left (h.second hl hw hn q) hp.le]

end FCI.Box
