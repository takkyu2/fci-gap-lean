module

public import FCI.SeamRow

/-!
# Untwisted density pair and charge offset in each cell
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

def density (x : Cell L H) (i : Fin 2) : EndC L H := bilinear (x,i) (x,i)

def pairSite (x : Cell L H) := density x 0 * density x 1

def excess (x : Cell L H) := ∑ i, density x i - (3:ℂ)⁻¹ • (1 : EndC L H)

def perSite (μ : ℝ) (x : Cell L H) := pairSite x - (μ:ℂ) • excess x

omit [NeZero L] [NeZero H] in
theorem seam_density (x : Cell L H) (i : Fin 2) (t : Twist) :
    Flow.pull (seamUnit x t) (density x i) = density x i := by
  rw [density,wire_bilinear,wire_same,one_smul]

omit [NeZero L] [NeZero H] in
theorem seam_site (x : Cell L H) (μ : ℝ) (t : Twist) :
    phased seamUnit x (perSite μ x) t = perSite μ x := by
  simp only [phased,perSite,pairSite,excess,map_sub,map_smul,map_sum,
    pull_mul (seam_unit x t),seam_density,seam_one]

theorem site_radius (x : Cell L H) (μ : ℝ) : Disk x 0 (perSite μ x) := by
  have hs (i) : Supported (sites (inside x 0)) 0 (density x i) :=
    bilinear_support (inside_center le_rfl x) (inside_center le_rfl x) i i
  exact ((hs 0).mul (hs 1)).sub
    (((Supported.sum (fun i _ => hs i)).sub ((Supported.one _).smul _)).smul _)

omit [NeZero L] [NeZero H] in
theorem site_cost (x : Cell L H) (μ : ℝ) : ‖perSite μ x‖ ≤ 1+|μ| * 3 := by
  have hd (i) : ‖density x i‖ ≤ 1 := bilinear_bound ..
  have hp : ‖pairSite x‖ ≤ 1 :=
    (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) (hd 1)).trans (hd 0))
  have ht : ‖∑ i, density x i‖ ≤ 2 := by
    refine (norm_sum_le ..).trans ((sum_le_sum (s := univ) fun i _ => hd i).trans_eq ?_)
    simp
  have hu : ‖(1 : EndC L H)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [one_apply_eq_self,one_mul]
  have he : ‖excess x‖ ≤ 3 := by
    refine (norm_sub_le ..).trans ?_
    rw [norm_smul,norm_inv,Complex.norm_ofNat]
    linarith
  refine (norm_sub_le ..).trans (add_le_add hp ?_)
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left he (abs_nonneg _)

omit [NeZero L] [NeZero H] in
theorem pair_sum (L H : ℕ) : ∑ x : Cell L H, pairSite x = boundedOp (repulsion (Cell L H)) := by
  apply ContinuousLinearMap.ext
  intro v
  change _ = repulsion (Cell L H) v
  rw [sum_apply,repulsion,LinearMap.sum_apply]
  rfl

omit [NeZero L] [NeZero H] in
theorem occupation_sum (L H : ℕ) :
    ∑ x : Cell L H, ∑ i, density x i = boundedOp (charge (Orb (Cell L H))) := by
  apply ContinuousLinearMap.ext
  intro v
  have hh : charge (Orb (Cell L H)) v = ∑ i, occ i v := by
    simp [charge,dΓ,Matrix.one_apply,ite_smul,occ,LinearMap.sum_apply]
  change _ = charge (Orb (Cell L H)) v
  rw [hh]
  simp only [sum_apply,Fintype.sum_prod_type]
  rfl

omit [NeZero L] [NeZero H] in
theorem excess_sum (hn : L*H = 3*N) :
    ∑ x : Cell L H, excess x = boundedOp (charge (Orb (Cell L H))) - (N:ℂ) • 1 := by
  simp only [excess,sum_sub_distrib,occupation_sum]
  rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,hn,
    ← Nat.cast_smul_eq_nsmul ℂ,smul_smul,Nat.cast_mul,Nat.cast_ofNat,
    mul_right_comm, mul_inv_cancel₀ (by norm_num : (3:ℂ) ≠ 0),one_mul]

end Flux
end FCI.Box
