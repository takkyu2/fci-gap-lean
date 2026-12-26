module

public import FCI.Determinant

/-!
# Unfolding one of the two lines in the determinant
-/

@[expose] public section
noncomputable section
open Real Finset Filter Topology
open scoped ComplexConjugate InnerProductSpace
namespace FCI.Box
open _root_.FCI.Frame JetSeries

variable {L H m : ℕ} (t : Deformation)

def oneDet (L H : ℕ) (t : Deformation) (x y : ℂ) :=
  carrier x y * (overlapJet L H t x y 1 1 + (y-x) * overlapJet L H t x y 1 0)

def oneKernel (t : Deformation) (v : Space L H) (x y : ℂ) :=
  oneDet L H t x y * ⟪bn t v x,bn t v y⟫_ℂ

theorem carrier_cont : Continuous (Function.uncurry carrier) := by
  change Continuous (fun p : ℂ × ℂ => carrier p.1 p.2)
  unfold carrier
  have := env_cont
  fun_prop

theorem overlap_cont (L H : ℕ) (n k : ℕ) (hn : n ≤ 1) (hk : k ≤ 1) :
    Continuous (fun p : ℂ × ℂ => overlapJet L H t p.1 p.2 n k) := by
  have h (i : Index L H) (a : ℕ) (ha : a ≤ 1) : Continuous (fun x => basisJet t x a i) := by
    have h₀ := (basis_diff t i).continuous
    have h₁ := (basis_diff t i).deriv.continuous
    have h₂ := env_cont
    interval_cases a <;> simp only [basisJet_zero,basisJet_one] <;> fun_prop
  exact continuous_finsetSum _ fun i _ => ((h i n hn).comp continuous_fst).mul
    (continuous_star.comp ((h i k hk).comp continuous_snd))

theorem oneDet_cont (L H : ℕ) : Continuous (Function.uncurry (oneDet L H t)) :=
  carrier_cont.mul ((overlap_cont t L H 1 1 le_rfl le_rfl).add
    ((continuous_snd.sub continuous_fst).mul (overlap_cont t L H 1 0 le_rfl (by decide))))

theorem oneKernel_cont (v : Space L H) : Continuous (Function.uncurry (oneKernel t v)) :=
  (oneDet_cont t L H).mul (((bn_cont t v).comp continuous_fst).inner
    ((bn_cont t v).comp continuous_snd))

theorem oneKernel_move (v : Space L H) (x y : ℂ) (j : Site) :
    oneKernel t v x (y+periods L H j) =
      (weightImage L H t x y j * overlapJet L H t x y 1 1 -
       weightImage L H t x y j * (-separation L H x y j) * overlapJet L H t x y 1 0) *
        ⟪bn t v x,bn t v y⟫_ℂ := by
  have hu : conj (windPhase L H t j y) * windPhase L H t j y = 1 := by
    rw [Complex.conj_mul',wind_norm]; norm_num
  simp only [oneKernel,oneDet,overlap_move,bn_move,inner_smul_right,weight_lift,separation]
  linear_combination (windPhase L H t j y * carrier x (y+periods L H j) *
    (overlapJet L H t x y 1 1 + (y+periods L H j-x) * overlapJet L H t x y 1 0) *
      ⟪bn t v x,bn t v y⟫_ℂ) * hu

variable [NeZero L] [NeZero H]

theorem oneKernel_sum (v : Space L H) (x y : ℂ) :
    HasSum (fun j => oneKernel t v x (y+periods L H j)) (kernelDet t v (x,y)) := by
  have hh := (((overlap_series L H t x y 0 0).mul_right (overlapJet L H t x y 1 1)).sub
    ((overlap_series L H t x y 0 1).mul_right (overlapJet L H t x y 1 0))).mul_right
      ⟪bn t v x,bn t v y⟫_ℂ
  simp only [oneKernel_move,kernelDet,jetDet]
  simpa only [coeff_base,pow_zero,mul_one,coeff_01] using hh

theorem oneDet_error (hl : m ≤ L) (hh : m ≤ H) (x y : ℂ) :
    ‖oneDet L H t x y - carrier x y ^ 2‖ ≤
      (windingError m 1 1 + ‖y-x‖ * windingError m 1 0) * exp (-‖y-x‖^2/4) := by
  let e := fun k => overlapJet L H t x y 1 k - carrier x y * imageCoeff (y-x) 1 k
  have he : oneDet L H t x y - carrier x y ^ 2 =
      carrier x y * (e 1 + (y-x) * e 0) := by
    simp only [oneDet,e,coeff_11,coeff_base,pow_one]
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
    ring
  rw [he,norm_mul,carrier_norm]
  apply le_trans (mul_le_mul_of_nonneg_left (norm_add_le ..) (exp_pos _).le)
  rw [norm_mul]
  have hh' := add_le_add (overlap_error hl hh t x y 1 1)
    (mul_le_mul_of_nonneg_left (overlap_error hl hh t x y 1 0) (norm_nonneg (y-x)))
  refine (mul_le_mul_of_nonneg_left hh' (exp_pos _).le).trans_eq ?_
  rw [← mul_assoc ‖y-x‖,← add_mul,mul_left_comm,← exp_add]
  congr 2
  ring

end FCI.Box
