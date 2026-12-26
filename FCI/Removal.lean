module

public import FCI.ScreenEnergy

/-!
# Arbitrarily accurate local particle removal on physical space

A single finite particle budget works for all boxes and twists. The
outcomes used on a given box are independent of the twist.
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.Box
open Fock Screen

structure Removal {L H : ℕ} [NeZero L] [NeZero H] {J : Type} [Fintype J]
    (u : Cell L H) (R K ε : ℝ) (T : Space L H → J → Space L H) : Prop where
  norm : ∀ v, ∑ j, ‖T v j‖^2 = ‖v‖^2
  charge : ∀ N v, ∑ j, signed N (T v j) ≤ signed N v + K * ‖v‖^2
  energy : ∀ t v, ∑ j, aux t (T v j) ≤ far t u R v + ε * ‖v‖^2

theorem removal {R ε : ℝ} (hR : 1 ≤ R) (he : 0 < ε) :
    ∃ K ≥ (0:ℝ), ∀ {L H : ℕ} [NeZero L] [NeZero H] (u : Cell L H),
      ∃ (J : Type) (_ : Fintype J) (T : Space L H → J → Space L H), Removal u R K ε T := by
  obtain ⟨P,hp⟩ := instrument
  obtain ⟨m,hm⟩ := exists_nat_gt (6*lossCost P * (1176*moment P.r) / ε)
  let n := m+1
  have hn : 0 < n := Nat.succ_pos _
  have hd : 6*lossCost P * (1176*moment P.r / n) ≤ ε := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < (n:ℝ)),mul_comm ε]
    exact ((div_lt_iff₀ he).mp hm).le.trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ _)) he.le)
  refine ⟨98 * (2*shell R n)^2,by positivity,fun {L H} _ _ u => ?_⟩
  let f := base u R n
  have hf (y) : f y ∈ Set.Icc (0:ℝ) 1 := base_ok u y R hn
  have ht := transmit_ok hf
  obtain ⟨J,hJ,T,hT⟩ := diagonal_loss ht
  refine ⟨J,hJ,T,hT.norm,fun N v => ?_,fun t v => ?_⟩
  · exact (hT.charge ht v N).trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (base_loss u hR n) (sq_nonneg _)) _)
  · apply (total_energy hp hf hT t (fun _ hx =>
      base_full (zero_lt_one.trans_le hR) hn hx) v).trans
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (base_cost u P.pos hR hn)
        (mul_nonneg (by norm_num) (lossCost_nn _))).trans hd) (sq_nonneg _)) _

theorem Removal.lower {L H : ℕ} [NeZero L] [NeZero H] {J : Type} [Fintype J]
    {u : Cell L H} {R K ε s a : ℝ} {t : Twist} {N : ℕ}
    {T : Space L H → J → Space L H} (h : Removal u R K ε T) (hs : 0 ≤ s)
    (hmin : ∀ v : Space L H, a * ‖v‖^2 ≤ penalized N s t v) (v : Space L H) :
    a * ‖v‖^2 ≤ far t u R v + s*signed N v + (ε + s*K) * ‖v‖^2 := by
  have he := sum_le_sum (s := univ) (fun j _ => hmin (T v j))
  simp only [penalized,sum_add_distrib,← mul_sum,h.norm] at he
  linarith only [he,h.energy t v,mul_le_mul_of_nonneg_left (h.charge N v) hs]

end FCI.Box
