module

public import FCI.AuxOperator

/-!
# The charge after a local hit and its distant energy
-/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory
open scoped InnerProductSpace
namespace FCI.Box
open Fock _root_.FCI.Frame

variable {L H N : ℕ}

def debt (L H N : ℕ) : Op (Orb (Cell L H)) :=
  (N:ℂ) • LinearMap.id - charge _

def shiftedAux (L H N : ℕ) (s : ℝ) (t : Twist) : Op (Orb (Cell L H)) :=
  auxOp L H t + (s:ℂ) • debt L H N

theorem debt_symm : (debt L H N).IsSymmetric := by
  have h : (charge (Orb (Cell L H))).IsSymmetric := by
    apply Level.symm
    simp [charge,dΓ_adj]
  intro v w
  simp only [debt, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,h v w,map_natCast]

theorem debt_energy (N : ℕ) (v : Space L H) : energy (debt L H N) v = signed N v := by
  rw [signed,signed_eq,count_energy,energy,debt,LinearMap.sub_apply,LinearMap.smul_apply,
    LinearMap.id_apply,inner_sub_right,Complex.sub_re,inner_smul_right,nat_re]
  rfl

theorem shifted_symm (s : ℝ) (t : Twist) : (shiftedAux L H N s t).IsSymmetric := by
  intro v w
  rw [shiftedAux,LinearMap.add_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,
    inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    aux_symm t v w,debt_symm v w]

theorem debt_hit (N : ℕ) (t : Twist) (x : Cell L H) (i : Kind) (z : ℂ) (v : Space L H) :
    signed N (hit t x i z v) ≤
      (⟪hit t x i z v, hit t x i z (debt L H N v)⟫_ℂ).re + 2 * ‖hit t x i z v‖^2 := by
  let fs := eventRows t x i z
  have hit_eq : debt L H N (word fs v) =
      word fs (debt L H N v) + (fs.length : ℂ) • word fs v := by
    simp only [debt,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,map_sub,map_smul,
      lower_word]
    abel
  have hl : (fs.length:ℝ) ≤ 2 := by cases i <;> simp [fs,eventRows,button,leakWord]
  rw [← debt_energy,energy]
  change (⟪word fs v, debt L H N (word fs v)⟫_ℂ).re ≤ _
  rw [hit_eq,inner_add_right,Complex.add_re,inner_smul_right,nat_re]
  exact add_le_add_right (mul_le_mul_of_nonneg_right hl (sq_nonneg _)) _

variable [NeZero L] [NeZero H]

theorem shifted_energy (N : ℕ) (s : ℝ) (t : Twist) (v : Space L H) :
    energy (shiftedAux L H N s t) v = penalized N s t v := by
  rw [penalized,← aux_energy,← debt_energy,shiftedAux]
  simp only [energy,LinearMap.add_apply,LinearMap.smul_apply,inner_add_right,inner_smul_right,
    Complex.add_re,Complex.re_ofReal_mul]

def distant (t : Twist) (x : Cell L H) (R : ℝ) (i : Kind) (v : Space L H) :=
  ∫ z in tile 1 1 0, intensity i z * far t x R (hit t x i z v)

def retained (t : Twist) (R : ℝ) (v : Space L H) := ∑ x, ∑ i, distant t x R i v

theorem retained_nn (t : Twist) (R : ℝ) (v : Space L H) :
    0 ≤ retained t R v :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => integral_nonneg fun _ =>
    mul_nonneg (intensity_nn ..) (far_nn ..)

variable {J : Type} [Fintype J] {s a R K ε : ℝ} {x : Cell L H}
    {t : Twist} {T : Space L H → J → Space L H}

theorem Removal.piece (h : Removal x R K ε T) (hs : 0 ≤ s)
    (hmin : ∀ v : Space L H, a * ‖v‖^2 ≤ penalized N s t v) (i : Kind) (v : Space L H) :
    (a-ε-s*(K+2)) * (∫ z in tile 1 1 0, intensity i z * ‖hit t x i z v‖^2) ≤
      distant t x R i v + s * (⟪v, Box.piece t x i (debt L H N v)⟫_ℂ).re := by
  have hr : IntegrableOn (fun z => intensity i z * far t x R (hit t x i z v)) (tile 1 1 0) :=
    ((intensity_cont i).mul ((far_cont t x R).comp (hit_cont t x i v))).continuousOn.integrableOn_compact
      (compact_tile ..)
  have hd : IntegrableOn (fun z => s * (intensity i z *
      (⟪hit t x i z v,hit t x i z (debt L H N v)⟫_ℂ).re)) (tile 1 1 0) :=
    (continuous_const.mul ((intensity_cont i).mul (Complex.continuous_re.comp
      ((hit_cont t x i v).inner (hit_cont t x i _))))).continuousOn.integrableOn_compact
        (compact_tile ..)
  rw [distant,piece_re,← integral_const_mul,← integral_const_mul,← integral_add hr hd]
  apply setIntegral_mono_on ((event_int t x i v).const_mul _) (hr.add hd)
    (compact_tile ..).measurableSet
  intro z _
  have he := h.lower hs hmin (hit t x i z v)
  have hx := mul_le_mul_of_nonneg_left (debt_hit N t x i z v) hs
  simp only [Pi.add_apply]
  linarith only [mul_le_mul_of_nonneg_left he (intensity_nn i z),
    mul_le_mul_of_nonneg_left hx (intensity_nn i z)]

theorem lower_retained (h : ∀ u : Cell L H,
    ∃ (J : Type) (_ : Fintype J) (T : Space L H → J → Space L H), Removal u R K ε T)
    (hs : 0 ≤ s) (hmin : ∀ v : Space L H, a * ‖v‖^2 ≤ penalized N s t v) (v : Space L H) :
    (a-ε-s*(K+2)) * aux t v ≤
      retained t R v + s * (⟪v, auxOp L H t (debt L H N v)⟫_ℂ).re := by
  rw [← cell_aux]
  simp only [auxOp,localOp,cellCost,retained,LinearMap.sum_apply,inner_sum,
    Complex.re_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  obtain ⟨B,hB,U,hU⟩ := h x
  exact sum_le_sum fun i _ => hU.piece hs hmin i v

end FCI.Box
