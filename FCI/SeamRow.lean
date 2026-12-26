module

public import FCI.SeamHop

/-!
# Canonical hopping rows for both orbitals at the origin of the twist cell
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
namespace FCI.Box
open Cooling Fock Screen Flow Flow.Resolution
namespace Flux

variable {L H : ℕ} [NeZero L] [NeZero H] {r R ρ δ η m b M ε : ℝ}
    {A B C D K J U : EndC L H} {x y : Cell L H} {V : Submodule ℂ (Space L H)}
    {n : ℕ} {t : Twist}
variable {X Y P G : EndC L H} {d : Twist} {c s : ℝ}
variable {F Q : Field L H} {W : Cell L H → Field L H}

open _root_.FCI.Frame
open scoped Fin.CommRing ComplexConjugate
variable {z : Cell L H} {u v : Site}

variable {D₀ : ℝ} {Y₁ Y₂ : Terms L H}


open Harmonic
variable {R₀ N : ℕ} {μ : ℝ} {i j : Fin 2}

open Motion (strand strands)
open Radius (Series)

omit [NeZero L] [NeZero H] in
theorem wire_bilinear (x y : Cell L H) (i j : Fin 2) (t : Twist) :
    Flow.pull (seamUnit x t) (bilinear (x,i) (y,j)) =
      wire x y t • bilinear (x,i) (y,j) := by
  rw [bilinear,pull_mul (seam_unit x t),seam_ann,seam_create]
  simp only [wire_same,map_one,one_smul,mul_smul_comm]

theorem seam_strand (hr : 4*(R₀:ℝ) < (min L H:ℕ)) (x : Cell L H) (t : Twist) :
    phased seamUnit x (strand (fold L H 0 (cut R₀)) x) t = strand (fold L H t (cut R₀)) x := by
  simp only [strand,phased,map_sum,map_smul,wire_bilinear,cut_wire hr t,smul_smul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun y _ => sum_congr rfl fun j _ => by
    rw [mul_comm]

theorem cut_disk (R₀ : ℕ) (x : Cell L H) (t : Twist) :
    Disk x (2*R₀) (strand (fold L H t (cut R₀)) x) := by
  refine Supported.sum fun i _ => Supported.sum fun y _ => Supported.sum fun j _ => ?_
  rcases le_or_gt (sep x y) (2*(R₀:ℝ)) with he|he
  · exact (bilinear_support (inside_center (by positivity) x)
      (mem_filter.mpr ⟨mem_univ y,he⟩) i j).smul _
  erw [cut_outside R₀ t he,zero_smul ℂ (bilinear (x,i) (y,j))]
  exact Supported.zero ..

theorem strand_norm {T : Hopping (Cell L H)} (hr : 0 < r) (hb : 0 ≤ b)
    (h : ∀ y i j, ‖T (x,i) (y,j)‖ ≤ decay (5*r) x y * b) :
    ‖strand T x‖ ≤ 4*volumeSum r*b := by
  have he : Series (fast L H hr) x
      (∑ _i : Fin 2, ∑ y, ∑ _j : Fin 2, decay r x y * b) (strand T x) :=
    Series.sum (fun i _ => Series.sum fun y _ => Series.sum fun j _ =>
      series_pair hr y i j (h y i j))
  refine he.norm.trans ?_
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,← mul_sum,← sum_mul]
  linarith only [mul_le_mul_of_nonneg_right (decay_sum hr x) hb]

theorem cut_cost (p : HopRate) (R₀ : ℕ) (x : Cell L H) (t : Twist) :
    ‖strand (fold L H t (cut R₀)) x‖ ≤ 4*volumeSum p.r*(p.C+p.C) := by
  apply strand_norm p.pos (add_nonneg p.nn p.nn)
  intro y i j
  have hi := p.tail_bound R₀ t x y i j
  rw [fold_sub,Matrix.sub_apply] at hi
  have hh : p.tail R₀ ≤ p.C := by
    have hp := p.pos
    exact mul_le_of_le_one_left p.nn (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)))
  rw [mul_add,add_comm]
  exact (norm_le_norm_sub_add ..).trans (add_le_add
    (hi.trans (mul_le_mul_of_nonneg_left hh (decay_pos ..).le)) (p.entry_bound t x y i j))

end Flux
end FCI.Box
