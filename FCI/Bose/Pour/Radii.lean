module

public import FCI.Bose.Pour.Detect
public import FCI.Wall

/-!
# Uniform choice of the radius before the torus and its twists
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Pour
open Fock Box MeasureTheory
open _root_.FCI.Frame
variable {L H n m : ℕ} {θ : Twist} {z w c : ℂ} {r R : ℝ} {ψ : Space L H}
variable {x y : Cell L H} {p : Orb (Cell L H)}

variable [NeZero L] [NeZero H]
open Grid
variable {U : Finset ℂ} {j : ℕ}

structure Enough (U : Finset ℂ) (n : ℕ) : Prop where
  base : Large {0} n
  reach : ∀ c ∈ U, 3000*‖c‖ ≤ n
  price : (U.card:ℝ)*3200 ≤ (Grid.radius n)^2/2000

theorem enough (U : Finset ℂ) : ∃ m, ∀ n ≥ m, Enough U n := by
  obtain ⟨m,hm⟩ := large_radii {0}
  obtain ⟨a,ha⟩ := exists_nat_gt (3000 * ∑ z ∈ U, ‖z‖)
  obtain ⟨b,hb⟩ := exists_nat_gt ((2000:ℝ) * U.card * 3200)
  refine ⟨a+b+m,fun n hn => ⟨hm n (by omega),fun z hz => ?_,?_⟩⟩
  · exact (mul_le_mul_of_nonneg_left
      (single_le_sum (f := fun w => ‖w‖) (fun w _ => norm_nonneg _) hz)
      (by norm_num : (0:ℝ) ≤ 3000)).trans (ha.le.trans (Nat.cast_le.mpr (by omega)))
  · have hh := (Nat.cast_le.mpr (by omega : b ≤ n)).trans (Grid.radius_ge n)
    nlinarith [Grid.large (hm n (by omega)).floor]

theorem Enough.rim (hn : Enough U n) (hc : c ∈ U) (hj : j ∈ shells n) :
    3000*‖c‖ ≤ Grid.D*j := by
  have he : (n:ℝ) ≤ j := by exact_mod_cast (mem_shells.mp hj).1
  exact (hn.reach c hc).trans (he.trans (by nlinarith [Grid.D_gt]))

theorem bill_bound (c : ℂ) (r : ℝ) :
    ∃ K ≥ (0:ℝ), ∀ {L H : ℕ} [NeZero L] [NeZero H] (t : Twist) (v : Space L H),
      ∑ x, bill c r x (field t v x) ≤ K * Canonical.spinHigh t v := by
  choose C hC hh using debit
  refine ⟨∑ s ∈ disk c (10*r), C s,sum_nonneg fun _ _ => hC _,fun {L H} _ _ t v => ?_⟩
  unfold bill
  rw [sum_comm,sum_mul]
  exact sum_le_sum fun s _ => hh s t v

def earning (c : ℂ) (j : ℕ) (t : Twist) (v : Space L H) :=
  ∑ x, gain (region x j) (field t v x c)

def credit (c : ℂ) (n : ℕ) (t : Twist) (v : Space L H) :=
  ∑ j ∈ shells n, Grid.factor j * earning c j t v

def reward (U : Finset ℂ) (n : ℕ) (t : Twist) (v : Space L H) :=
  ∑ c ∈ U, credit c n t v

theorem Cover.gain_one (h : Cover U) (hn : Enough U n) (hc : c ∈ U) (j : ℕ) :
    ∃ K ≥ (0:ℝ), j ∈ shells n → ∀ {L H : ℕ} [NeZero L] [NeZero H], Fits n L H →
      ∀ (t : Twist) (v : Space L H),
      (Grid.D*j)^2/4 * (∑ x, ‖field t v x c‖^2) ≤
        earning c j t v + 32*sense U t v + K * Canonical.spinHigh t v := by
  by_cases hj : j ∈ shells n
  · have hd := hn.rim hc hj
    obtain ⟨K,hK,hk⟩ := disk_gain (h.clear c hc) (hn.base.floor.trans (mem_shells.mp hj).1)
      (by linarith [norm_nonneg c])
    obtain ⟨A,hA,ha⟩ := bill_bound c (Grid.D*j)
    refine ⟨K*A,by positivity,fun _ {L H} _ _ hf t v => ?_⟩
    have hl : 2*(Grid.D*j) < L := by linarith [subradius hj,hf.horizontal]
    have hh : 2*(Grid.D*j) < H := by linarith [subradius hj,hf.vertical]
    have he := sum_le_sum (s := univ) fun x _ => hk hl hh x _ (field_diff t v x)
    rw [← mul_sum,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum] at he
    unfold earning
    linarith only [he,h.rim_bound t v hd,mul_le_mul_of_nonneg_left (ha t v) hK]
  · exact ⟨0,le_rfl,fun hs => (hj hs).elim⟩

end FCI.Bose.Pour
