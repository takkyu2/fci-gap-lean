module

public import FCI.LocalShift

/-!
# Triangular change of derivatives and covariance of both contacts
-/

@[expose] public section
noncomputable section
open Real Finset
open scoped ComplexConjugate
namespace FCI.Box
open _root_.FCI.Frame Fock Jets

variable {L H : ℕ} [NeZero L] [NeZero H]
variable (θ : Twist) (x : Cell L H) (s : Site) (w : ℂ)

theorem row_move_one (p : Orb (Cell L H)) :
    deriv (localRow θ x p) (w+Z s) = bridge θ x s w *
      (deriv (localRow θ (land x s) p) w + conj (Z s)*localRow θ (land x s) p w) := by
  have hd := ((local_diff θ x p) (w+Z s)).hasDerivAt.comp w ((hasDerivAt_id' w).add_const (Z s))
  have h := (bridge_deriv θ x s w).mul ((local_diff θ (land x s) p) w).hasDerivAt
  simp only [Function.comp_def,row_move,mul_one] at hd
  rw [hd.unique h]
  ring

theorem row_move_two (p : Orb (Cell L H)) :
    deriv (deriv (localRow θ x p)) (w+Z s) = bridge θ x s w *
      (deriv (deriv (localRow θ (land x s) p)) w +
       2*conj (Z s)*deriv (localRow θ (land x s) p) w +
       conj (Z s)^2 * localRow θ (land x s) p w) := by
  have hd := ((local_diff θ x p).deriv (w+Z s)).hasDerivAt.comp w
    ((hasDerivAt_id' w).add_const (Z s))
  have h := (bridge_deriv θ x s w).mul (((local_diff θ (land x s) p).deriv w).hasDerivAt.add
    (((local_diff θ (land x s) p) w).hasDerivAt.const_mul (conj (Z s))))
  simp only [Function.comp_def,row_move_one,mul_one] at hd
  rw [hd.unique h,Pi.add_apply]
  ring

def localJet (θ : Twist) (x : Cell L H) (w : ℂ) := jets (localRow θ x) w

theorem move_base :
    localJet θ x (w+Z s) 0 = bridge θ x s w • localJet θ (land x s) w 0 := by
  simp only [localJet,jets,iteratedDeriv_zero,row_move,mode,smul_sum,mul_smul]

theorem move_linear :
    localJet θ x (w+Z s) 1 = bridge θ x s w •
      (localJet θ (land x s) w 1 + conj (Z s) • localJet θ (land x s) w 0) := by
  simp only [localJet,jets,iteratedDeriv_zero,iteratedDeriv_one,row_move_one,mode,
    smul_sum,mul_smul,add_smul,sum_add_distrib,smul_add]

theorem move_quad :
    localJet θ x (w+Z s) 2 = bridge θ x s w •
      (localJet θ (land x s) w 2 + (2*conj (Z s)) • localJet θ (land x s) w 1 +
       conj (Z s)^2 • localJet θ (land x s) w 0) := by
  simp only [localJet,jets,show (2:ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_zero,
    row_move_two,mode,smul_sum,mul_smul,add_smul,sum_add_distrib,smul_add]

def probe (b : Scan) (θ : Twist) (v : Space L H) (x : Cell L H) :=
  b.read (localRow θ x) v

omit [NeZero L] [NeZero H] in
theorem probe_diff (b : Scan) (v : Space L H) : Differentiable ℂ (probe b θ v x) :=
  b.diff (local_diff θ x) _

theorem probe_shift (b : Scan) (v : Space L H) :
    probe b θ v x (w+Z s) = bridge θ x s w ^ b.p • probe b θ v (land x s) w := by
  let A := localJet θ (land x s) w
  have ha : Anti A := anti _ _
  have he (i : ℕ) (u : Space L H) : A i (A i u) = 0 := square ha i u
  have h0 : A 0 (A 1 (A 0 v)) = 0 := by rw [ha 0 1,he,map_zero,neg_zero]
  unfold A at he h0
  let F := localJet θ x (w+Z s)
  cases b with
  | two =>
    change F 0 (F 1 v) = _ ^ 2 • A 0 (A 1 v)
    unfold F A
    rw [move_base,move_linear]
    simp only [LinearMap.smul_apply,LinearMap.add_apply,map_smul,map_add,he,smul_zero,
      add_zero,sq,mul_smul]
  | three =>
    change F 0 (F 1 (F 2 v)) = _ ^ 3 • A 0 (A 1 (A 2 v))
    unfold F A
    rw [move_base,move_linear,move_quad]
    simp only [LinearMap.smul_apply,LinearMap.add_apply,map_add,map_smul,he,map_zero,h0,
      smul_zero,add_zero,pow_succ,pow_zero,one_mul,mul_smul]

end FCI.Box
