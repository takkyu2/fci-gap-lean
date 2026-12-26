module

public import FCI.SensorError

/-!
# A finite volume charge gain from either detector

The estimate holds for every sufficiently large radius. The positive
coefficient 1/600 is common to all of them. The adverse local cost can
depend on that radius but is fixed before the volume or twist is chosen.
-/

@[expose] public section
noncomputable section
open Real Finset
namespace FCI.Box
open Fock Grid
open _root_.FCI.Frame (Site Z)

structure Large (U : Finset ℂ) (n : ℕ) : Prop where
  floor : 1000 ≤ n
  cover : ∀ z ∈ U, 2000*‖z‖ ≤ radius n
  bound : (U.card:ℝ)*netFactor ≤ (radius n)^2/600

theorem large_radii (U : Finset ℂ) : ∃ m, ∀ n ≥ m, Large U n := by
  obtain ⟨a,ha⟩ := exists_nat_gt (2000 * ∑ z ∈ U, ‖z‖)
  obtain ⟨b,hb⟩ := exists_nat_gt (600 * U.card * netFactor)
  refine ⟨a+b+1000,fun n hn => ⟨by omega,fun z hz => ?_,?_⟩⟩
  · exact (mul_le_mul_of_nonneg_left
      (single_le_sum (f := fun w => ‖w‖) (fun w _ => norm_nonneg _) hz)
      (by norm_num : (0:ℝ) ≤ 2000)).trans (ha.le.trans
        ((Nat.cast_le.mpr (by omega : a ≤ n)).trans (radius_ge n)))
  · have hh := (Nat.cast_le.mpr (by omega : b ≤ n)).trans (radius_ge n)
    nlinarith [large (n := n) (by omega)]

structure Fits (n L H : ℕ) : Prop where
  left : 3 ≤ L
  right : 3 ≤ H
  horizontal : 2*radius n < L
  vertical : 2*radius n < H

variable {L H n : ℕ} [NeZero L] [NeZero H] {U : Finset ℂ}

def yieldAt (b : Scan) (c : ℂ) (j : ℕ) (t : Twist) (v : Space L H) :=
  ∑ x, gain b (patch c (land x) j) (probe b t v x c)

def payment (b : Scan) (c : ℂ) (n : ℕ) (t : Twist) (v : Space L H) :=
  ∑ j ∈ shells n, Grid.factor j * yieldAt b c j t v

def reward (U : Finset ℂ) (b : Scan) (n : ℕ) (t : Twist) (v : Space L H) :=
  ∑ c ∈ U, payment b c n t v

theorem Net.anchor (h : Net U) (b : Scan) (hn : Large U n) (c : ℂ) :
    ∃ K ≥ (0:ℝ), c ∈ U → ∀ {L H : ℕ} [NeZero L] [NeZero H], Fits n L H →
      ∀ (t : Twist) (v : Space L H),
      (radius n)^2/300 * (∑ x, ‖probe b t v x c‖^2) ≤
      payment b c n t v + netFactor * sense U b t v + K * stageCost U b t v := by
  by_cases hc : c ∈ U
  · obtain ⟨K,hK,hg⟩ := disk_deficit b (h.clear c hc) hn.floor
    obtain ⟨A,hA,ha⟩ := h.fines b c n hK
    refine ⟨A,hA,fun _ {L H} _ _ hf t v => ?_⟩
    have hs := sum_le_sum (s := univ) fun x _ =>
      hg hf.left hf.right t (land x) (probe b t v x)
        (disk_injective x c hf.horizontal hf.vertical) (probe_diff t x b v)
    rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_comm] at hs
    refine hs.trans (add_le_add (add_le_add ?_
      (h.boundary b t v hn.floor (hn.cover _ hc))) (ha t v))
    simp only [payment,yieldAt,mul_sum,le_refl]
  · exact ⟨0,le_rfl,fun h => (hc h).elim⟩

theorem Net.net_gain (h : Net U) (b : Scan) (hn : Large U n) :
    ∃ K ≥ (0:ℝ), ∀ {L H : ℕ} [NeZero L] [NeZero H], Fits n L H →
      ∀ (t : Twist) (v : Space L H), (radius n)^2/600 * sense U b t v ≤
      reward U b n t v + K * stageCost U b t v := by
  choose C hC hh using h.anchor b hn
  refine ⟨∑ c ∈ U, C c,sum_nonneg fun _ _ => hC _,fun {L H} _ _ hf t v => ?_⟩
  have ht := sum_le_sum (s := U) fun c hc => hh c hc hf t v
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← sum_mul] at ht
  have hc := mul_le_mul_of_nonneg_right hn.bound (sense_nn b t v U)
  unfold reward
  change (radius n)^2/300 * sense U b t v ≤ _ at ht
  linarith only [hc,ht]

end FCI.Box
