module

public import FCI.Bose.Pour.Drive

/-!
# Sums of the variation on translated observables with one or two centres
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Pour
open Fock Box Grid
open _root_.FCI.Frame (Site Z)
variable {L H N n j : ℕ} {U : Finset ℂ} {P : Envelope} {t : Twist} {c : ℂ}
variable [NeZero L] [NeZero H]

def rates (P : Envelope) (U : Finset ℂ) := U.card * P.channelCost

theorem rates_nn (P : Envelope) (U : Finset ℂ) : 0 ≤ rates P U :=
  mul_nonneg (Nat.cast_nonneg _) P.channel_nn

section
variable (P : Envelope) (σ : Equiv.Perm (Cell L H))

theorem overlap_sum (f d : Cell L H → Word L H) (v : Space L H) :
    ∑ u, ∑ x, P.reach x (σ x) u * (readout (f x) v + readout (d u) v) ≤
      P.reachCost * (pool f v + pool d v) := by
  simp only [mul_add,sum_add_distrib,pool]
  apply add_le_add
  · rw [sum_comm,mul_sum]
    exact sum_le_sum fun x _ => by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (P.reach_out σ x) (sq_nonneg _)
  · rw [mul_sum]
    exact sum_le_sum fun u _ => by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (P.reach_in σ u) (sq_nonneg _)

theorem total_miss (hn : 0 < n) (f d : Cell L H → Word L H) (v : Space L H) :
    ∑ u, ∑ j ∈ shells n, Grid.factor j *
        ∑ x, P.missCost * P.reach x (σ x) u * (readout (f x) v + readout (d u) v) ≤
      P.missTotal * (pool f v + pool d v) := by
  rw [sum_comm]
  simp only [mul_assoc P.missCost,← mul_sum,← sum_mul]
  rw [Envelope.missTotal,mul_assoc,mul_assoc]
  exact mul_le_mul (factors hn)
    (mul_le_mul_of_nonneg_left (overlap_sum P σ f d v) P.miss_nn)
    (mul_nonneg P.miss_nn (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      mul_nonneg (P.reach_range ..).1 (add_nonneg (sq_nonneg _) (sq_nonneg _)))) (by norm_num)

end

namespace RefillData
variable {s X : ℝ} (a : RefillData P U t N L H) {f : Cell L H → Word L H}

theorem sum_change (hn : 0 < n) (hc : c ∈ U) (v : Space L H)
    (σ : Equiv.Perm (Cell L H)) (hX : 1 ≤ X)
    (w : Cell L H → ℕ → Cell L H → ℝ)
    (hw : ∀ u, ∑ j ∈ shells n, Grid.factor j * ∑ x, w u j x ≤ P.shellCost * X)
    (h : ∀ u j x, s * a.act c j u (readout (f x)) v ≤
        P.missCost * P.reach x (σ x) u * (readout (f x) v + readout (sensor t c u) v) +
        P.swapCost * w u j x * readout (sensor t c u) v) :
    s * a.mixAct n c (pool f) v ≤
      P.channelCost * X * (pool f v + sense U t v) := by
  let d := sensor (L := L) (H := H) t c
  have he := sum_le_sum (s := univ) fun u _ => sum_le_sum (s := shells n) fun j _ =>
    mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) fun x _ => h u j x) (factor_pos j).le
  have he' : s * a.mixAct n c (pool f) v =
      ∑ u, ∑ j ∈ shells n, Grid.factor j * ∑ x, s * a.act c j u (readout (f x)) v := by
    rw [mix_apply,mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by
      rw [mul_left_comm,← mul_sum]
      exact congrArg (Grid.factor j * ·) (congrArg (s * ·)
        (eval_sum univ (a.act c j u) (fun x => readout (f x)) v))
  rw [he']
  apply he.trans
  simp only [sum_add_distrib,mul_add (Grid.factor _)]
  have ht : ∑ u, ∑ j ∈ shells n, Grid.factor j *
      ∑ x, P.swapCost * w u j x * readout (d u) v ≤
      P.swapCost * (P.shellCost * X) * pool d v := by
    rw [pool,mul_sum]
    refine sum_le_sum fun u _ => ?_
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hw u) P.swap_nn)
      (show 0 ≤ readout (d u) v from sq_nonneg _)
    simpa only [mul_sum,sum_mul,mul_left_comm P.swapCost (Grid.factor _),
      mul_assoc (Grid.factor _)] using hh
  apply (add_le_add (total_miss P σ hn f d v) ht).trans
  have hp := zero_le_one.trans hX
  have hf := pool_nn f v
  have hd := pool_nn d v
  have hid : pool d v ≤ sense U t v := field_one hc t v
  rw [Envelope.channelCost,add_mul,add_mul]
  exact add_le_add
    (mul_le_mul (le_mul_of_one_le_right P.missTotal_nn hX) (add_le_add_right hid _)
      (add_nonneg hf hd) (mul_nonneg P.missTotal_nn hp))
    (by
      rw [mul_assoc P.swapCost P.shellCost]
      exact mul_le_mul_of_nonneg_left (hid.trans (le_add_of_nonneg_left hf)) (mul_nonneg P.swap_nn (mul_nonneg P.shell_nn hp)))

theorem total (hn : 0 < n) (v : Space L H) {Y : ℝ}
    (h : ∀ c ∈ U, s * a.mixAct n c (pool f) v ≤
      P.channelCost * ((Grid.radius n)^2*Y) * (pool f v + sense U t v)) :
    s * a.drive n (pool f) v ≤
      rates P U * Y * (pool f v + sense U t v) := by
  have hr := radius_pos hn
  rw [drive_apply,mul_left_comm,mul_sum]
  have ht := sum_le_card_nsmul U _ _ h
  rw [nsmul_eq_mul] at ht
  apply (mul_le_mul_of_nonneg_left ht (by positivity)).trans
  exact le_of_eq (by rw [rates]; field_simp)

theorem field_sign (hn : Enough U n) (v : Space L H)
    (σ : Equiv.Perm (Cell L H)) (ha : ∀ x, Active P x (σ x) (f x)) {s : ℝ} (hs : |s| ≤ 1) :
    s * a.drive n (pool f) v ≤ rates P U * (pool f v + sense U t v) := by
  rw [← mul_one (rates P U)]
  apply a.total hn.base.pos
  intro c hc
  apply a.sum_change hn.base.pos hc v σ (by rw [mul_one]; exact one_le_pow₀ hn.base.big)
    (fun u j x => P.tail x (σ x) (region u j))
  · intro u
    rw [mul_one]
    exact (P.averaged_tail σ hn.base (mem_singleton_self 0) u).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right P.wall_nn) (sq_nonneg _))
  · intro u j x
    obtain ⟨d,he⟩ := a.shot hc j u
    rw [he]
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans (d.outer (ha x) v)

theorem field_abs (hn : Enough U n) (v : Space L H)
    (σ : Equiv.Perm (Cell L H)) (ha : ∀ x, Active P x (σ x) (f x)) :
    |a.drive n (pool f) v| ≤ rates P U * (pool f v + sense U t v) := by
  have hp := a.field_sign hn v σ ha (s := 1) (by norm_num)
  have hm := a.field_sign hn v σ ha (s := -1) (by norm_num)
  exact abs_le.mpr ⟨by linarith only [hm],by linarith only [hp]⟩

theorem field_le (hn : Enough U n) (v : Space L H)
    (ha : ∀ x, Active P x x (f x)) (hg : ∀ g ∈ Bose.ground L H t N, ∀ x, chain (f x) g = 0) :
    a.drive n (pool f) v ≤ rates P U * (n:ℝ)⁻¹ * (pool f v + sense U t v) := by
  rw [← one_mul (a.drive n _ v)]
  apply a.total hn.base.pos
  intro c hc
  apply a.sum_change hn.base.pos hc v (Equiv.refl _) hn.base.thick
    (fun u j x => P.wall x (region u j))
  · intro u
    rw [← mul_assoc]
    exact (P.averaged_wall hn.base (mem_singleton_self 0) u).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left P.outer_nn) (sq_nonneg _)) (by positivity))
  · intro u j x
    obtain ⟨d,he⟩ := a.shot hc j u
    rw [he,one_mul]
    exact d.inside (ha x) (hg d.g d.ground_mem x) v

end RefillData

end FCI.Bose.Pour
