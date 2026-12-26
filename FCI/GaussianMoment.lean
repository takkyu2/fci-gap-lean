module

public import FCI.Harmonic

/-!
# Locality of the four Bargmann overlaps and smoothness of the symbol
-/

@[expose] public section
noncomputable section
open scoped ContDiff
open Real
namespace FCI.Harmonic
open Box _root_.FCI.Frame

theorem radius_aux (z : Site) : (radius z:ℝ) ≤ ‖Z z‖^2 := by
  have h : (radius z:ℤ) ≤ 3*(m z:ℤ) := by
    obtain ⟨hx,hy⟩ := coordinate z
    have hs (n : ℕ) : (n:ℤ) ≤ (n:ℤ)^2 := by
      cases n with
      | zero => simp
      | succ n =>
        have : 1 ≤ (n.succ:ℤ) := by omega
        nlinarith
    simp only [radius,Nat.cast_add]
    nlinarith [hs z.1.natAbs,hs z.2.natAbs,Int.natCast_nonneg (m z)]
  rw [Z_norm]
  exact le_trans (by exact_mod_cast h : (radius z:ℝ) ≤ 3*(m z:ℝ))
    (mul_le_mul_of_nonneg_right g_bounds.1.le (by positivity))

theorem jet_bound (i j : Fin 2) (u : ℂ) : ‖jet i j u‖ ≤ (1+‖u‖)^2 := by
  have h := (coeff_bound j (-u)).1
  rw [norm_neg] at h
  unfold jet
  split
  · nlinarith [norm_nonneg u,sq_nonneg ‖u‖]
  · apply (norm_add_le _ _).trans
    rw [norm_mul,RCLike.norm_conj]
    nlinarith [mul_le_mul_of_nonneg_left h (norm_nonneg u),(coeff_bound j (-u)).2,
      norm_nonneg u]

theorem gauss_weight {r : ℝ} (hr : r ≤ 1/8) (z : Site) :
    weight r z * (q^(m z) * (1+‖Z z‖)^2) ≤ 8 * rho z := by
  have hh : (1+‖Z z‖)^2 ≤ 8 * exp (‖Z z‖^2/4) := by
    nlinarith [sq_nonneg (‖Z z‖-1), Real.add_one_le_exp (‖Z z‖^2/4)]
  have hq := q_pos
  have hw := weight_pos r z
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ q^m z)) hw.le)
  rw [← decay,weight,rho,mul_left_comm _ 8,mul_left_comm _ 8,
    ← Real.exp_add,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  linarith [radius_aux z,mul_le_mul_of_nonneg_right hr
    (Nat.cast_nonneg (α := ℝ) (radius z)),sq_nonneg ‖Z z‖]

def atom (i j : Fin 2) (z : Site) : ℂ :=
  ((parity z:ℂ) * (q^(m z):ℝ)) * jet i j (Z z)

theorem atom_bound (i j : Fin 2) (z : Site) :
    ‖atom i j z‖ ≤ q^(m z) * (1+‖Z z‖)^2 := by
  have hq := q_pos
  have hp : ‖(parity z:ℂ)‖ = 1 := by unfold parity; split <;> simp
  rw [atom,norm_mul,norm_mul,hp,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_left (jet_bound i j _) (by positivity)

theorem atom_sum {r : ℝ} (hr : r ≤ 1/8) (i j : Fin 2) :
    Summable fun z => weight r z * ‖atom i j z‖ := by
  apply (rho_sum.mul_left 8).of_nonneg_of_le
    (fun z => mul_nonneg (weight_pos _ _).le (norm_nonneg _))
  exact fun z => (mul_le_mul_of_nonneg_left (atom_bound _ _ z) (weight_pos _ z).le).trans
    (gauss_weight hr z)

theorem atom_series (i j : Fin 2) (t : Twist) :
    HasSum (fun z => character z t * atom i j z) (G t.1 t.2 i j) := by
  have he : (fun z => character z t * atom i j z) = overlap t.1 t.2 i j := by
    funext z
    rw [character,linear_apply,atom,overlap,phase]
    ring
  rw [he]
  exact overlap_sum _ _ _ _

theorem G_smooth : Berry.Smooth (fun t => G t.1 t.2) := by
  intro i j
  have hh : Moments (atom i j) :=
    moments_of_exp (by norm_num : (0:ℝ) < 1/8) (atom_sum le_rfl _ _)
  simp_rw [← (atom_series i j _).tsum_eq]
  exact contDiff_infty.mpr fun n => smooth_series n hh

theorem F_smooth : ContDiff ℝ ∞ (fun t : Twist => (F t.1 t.2:ℂ)) := by
  simp_rw [← weighted_eq,weighted]
  exact (contDiff_const.mul (G_smooth 0 0)).add (contDiff_const.mul (G_smooth 1 1))

theorem P_smooth : Berry.Smooth (fun t => P t.1 t.2) := by
  intro i j
  simp only [P,scaled,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul]
  exact (F_smooth.inv fun _ => Complex.ofReal_ne_zero.mpr (positive _ _).ne').mul
    ((contDiff_const.mul (G_smooth i j)).mul contDiff_const)

theorem h_smooth : Berry.Smooth (fun t => h t.1 t.2) := by
  intro i j
  simp only [h,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply]
  apply ContDiff.mul _ (contDiff_const.sub (P_smooth i j))
  exact Complex.ofRealCLM.contDiff.comp (f := fun t : Twist => dispersion t.1 t.2)
    (by unfold dispersion; fun_prop)

end FCI.Harmonic
