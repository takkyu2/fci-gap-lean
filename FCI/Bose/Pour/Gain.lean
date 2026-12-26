module

public import FCI.Bose.Pour.Disk
public import FCI.Bose.Pour.Slack

/-!
# Charge gain after the two removed bosons and all sampling errors
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Pour
open Fock Box MeasureTheory
open _root_.FCI.Frame
variable {L H n m : ℕ} {θ : Twist} {z w c : ℂ} {r R : ℝ} {ψ : Space L H}
open Grid
open scoped Fin.CommRing
variable [NeZero L] [NeZero H]

def gain (S : Finset (Cell L H)) (v : Space L H) :=
  ((S.card:ℝ)/2 - 2) * ‖v‖^2 - countIn (sites S) v

def rim (c : ℂ) (r : ℝ) (f : ℂ → Space L H) :=
  exp (-(2*cap r)) * circleAverage (fun z => ‖f z‖^2) c (10*r)

def bill (c : ℂ) (r : ℝ) (x : Cell L H) (f : ℂ → Space L H) :=
  ∑ s ∈ disk c (10*r), cost (pick x s) f (Z s)

theorem extent (hn : 1000 ≤ n) : 1000 ≤ Grid.D*n := by
  have hn' : (1000:ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [D_gt]

theorem disk_gain (hc : c ∉ Set.range Z) (hn : 1000 ≤ n) (hh : ‖c‖ ≤ Grid.D*n) :
    ∃ K ≥ (0:ℝ), ∀ {L H : ℕ} [NeZero L] [NeZero H],
      2*(Grid.D*n) < L → 2*(Grid.D*n) < H →
      ∀ (x : Cell L H) (f : ℂ → Space L H), Differentiable ℂ f →
      (Grid.D*n)^2/4 * ‖f c‖^2 ≤ gain (region x n) (f c) +
        8 * rim c (Grid.D*n) f + K * bill c (Grid.D*n) x f := by
  have hr := extent hn
  have hr' : 2 ≤ Grid.D*n := by linarith
  obtain ⟨K,hK,h⟩ := count (c := c) (R := 10*(Grid.D*n)) (by linarith) (cap_one hr')
  refine ⟨2*K,by positivity,fun {L H} _ _ hL hH x f hf => ?_⟩
  have hi : Set.InjOn (land x) ↑(disk 0 (Grid.D*n)) := disk_injective x 0 hL hH
  have ht := tagged_count x n hi hc hr' hh (f c)
  have hu := ht.trans (h (pick x) f hf)
  have hs : (Grid.D*n)^2/4 + 2 + 2*((Grid.D*n)^2/10) ≤ ((region x n).card:ℝ)/2 := by
    rw [region,Box.patch,card_image_of_injOn hi]
    linarith only [patch_size hn,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1000) hr 2]
  unfold gain rim bill
  linarith only [hu,mul_le_mul_of_nonneg_right hs (sq_nonneg ‖f c‖),
    mul_le_mul_of_nonneg_right (slack hc hn) (sq_nonneg ‖f c‖)]

theorem shell_area (hn : 0 < n) :
    (Grid.radius n)^2/1000 ≤ ∑ j ∈ shells n, Grid.factor j * ((Grid.D*j)^2/4) := by
  have h : ∀ j ∈ shells n, (Grid.D^2 * n/8) ≤ Grid.factor j * ((Grid.D*j)^2/4) := by
    intro j hj
    have hj' : (n:ℝ) ≤ j := by exact_mod_cast (mem_shells.mp hj).1
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    rw [Grid.factor,le_inv_mul_iff₀ (by positivity)]
    have hh : 0 ≤ 2*(j:ℝ)^2 - (j+1)*n := by nlinarith
    linarith only [mul_nonneg (sq_nonneg Grid.D) hh]
  have he := sum_le_sum h
  rw [sum_const,nsmul_eq_mul,show (shells n).card = 99*n by rw [shells,Nat.card_Ico]; omega] at he
  apply le_trans _ he
  rw [Grid.radius]
  push_cast
  nlinarith [sq_nonneg (Grid.D*n)]

end FCI.Bose.Pour
