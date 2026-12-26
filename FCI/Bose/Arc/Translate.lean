module

public import FCI.Bose.Arc.Cells

/-!
# The projective translation law on the neutral spin algebra
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical.Arc
open Box Fock Cooling Flow

section
variable {L H : ℕ} [NeZero L] [NeZero H] (θ : Twist)
variable (a b : Cell L H)

def representative : Op (Index L H) := (Net.monomial (shiftCell a) (border_norm θ a)).choose

theorem represents :
    Net.Implements (representative θ a) (shiftCell a) (border θ a) :=
  (Net.monomial (shiftCell a) (border_norm θ a)).choose_spec

abbrev shiftOp := boundedOp (representative θ a)

theorem shift_isometry : shiftOp θ a ∈ _root_.unitary (EndC L H) :=
  shift_unit (represents θ a)

def translate := Flow.pull (shiftOp θ a)

theorem translate_mul (X Y : EndC L H) :
    translate θ a (X*Y) = translate θ a X * translate θ a Y :=
  pull_mul (shift_isometry θ a) _ _

theorem translate_adj (X : EndC L H) : translate θ a (star X) = star (translate θ a X) :=
  (pull_star _ _).symm

theorem translate_one : translate θ a 1 = 1 := by
  rw [translate,Flow.pull_apply,mul_one]; exact (shift_isometry θ a).1

theorem translate_ann (i : Index L H) :
    translate θ a (boundedOp (Bose.lower i)) = border θ a i • boundedOp (Bose.lower (shiftCell a i)) := by
  apply pull_intertwine (represents θ a)
  intro w
  rw [smul_apply,map_smul]
  exact (represents θ a).step i w

theorem translate_create (i : Index L H) :
    translate θ a (boundedOp (Bose.raise i)) =
      conj (border θ a i) • boundedOp (Bose.raise (shiftCell a i)) := by
  apply pull_intertwine (represents θ a)
  intro w
  rw [smul_apply,map_smul]
  exact Spin.lift_raise (represents θ a) i w

theorem cocycle (i : Index L H) :
    border θ a i * border θ b (shiftCell a i) =
      border θ b (a,0) * border θ (a+b) i := by
  rw [border,border,border,border,← chi_add,← chi_add,shiftCell_at]
  congr 1
  simp only [jumpCell,add_assoc]
  abel

theorem conjugate_border (i : Index L H) : conj (border θ a i) = (border θ a i)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [Complex.conj_mul',border_norm]
  simp
end

section
variable {L H : ℕ} [NeZero L] [NeZero H] (θ : Twist)
variable (a b : Cell L H)
variable {S : Finset (Index L H)} {A : Op (Index L H)} {d : ℤ}

theorem translate_body (h : Spin.Body S d A) :
    translate θ b (translate θ a (boundedOp A)) =
      border θ b (a,0)^d • translate θ (a+b) (boundedOp A) := by
  have ne : border θ b (a,0) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [border_norm]; exact one_ne_zero)
  induction h with
  | zero =>
    change translate θ b (translate θ a 0) = _ • translate θ (a+b) 0
    rw [map_zero,map_zero,map_zero,smul_zero]
  | one =>
    change translate θ b (translate θ a 1) = _ • translate θ (a+b) 1
    rw [translate_one,translate_one,translate_one,zpow_zero,one_smul]
  | @lower i _ =>
    rw [translate_ann,map_smul,translate_ann,translate_ann,← mul_smul,← mul_smul,
      zpow_one,cocycle]
    simp only [shiftCell_at,add_assoc]
  | @raise i _ =>
    rw [translate_create,map_smul,translate_create,translate_create,← mul_smul,← mul_smul,
      ← map_mul,cocycle,map_mul,_root_.zpow_neg_one,← conjugate_border]
    simp only [shiftCell_at,add_assoc]
  | @smul d A c _ ih =>
    change translate θ b (translate θ a (c • boundedOp A)) =
      _ • translate θ (a+b) (c • boundedOp A)
    rw [map_smul,map_smul,map_smul,ih,smul_comm c]
  | @add d A B _ _ ih ig =>
    change translate θ b (translate θ a (boundedOp A + boundedOp B)) =
      _ • translate θ (a+b) (boundedOp A + boundedOp B)
    rw [map_add,map_add,map_add,ih,ig,smul_add]
  | @comp d e A B _ _ ih ig =>
    change translate θ b (translate θ a (boundedOp A * boundedOp B)) =
      _ • translate θ (a+b) (boundedOp A * boundedOp B)
    rw [translate_mul,translate_mul,translate_mul,ih,ig,zpow_add₀ ne,smul_mul_assoc,
      mul_smul_comm,← mul_smul]

variable {X : EndC L H}

theorem translate_add (h : Spin.Supported S 0 X) :
    translate θ b (translate θ a X) = translate θ (a+b) X := by
  have hh := translate_body θ a b h
  rw [zpow_zero,one_smul] at hh
  exact hh

theorem translate_comm (h : Spin.Supported S 0 X) :
    translate θ b (translate θ a X) = translate θ a (translate θ b X) := by
  rw [translate_add θ a b h,translate_add θ b a h,add_comm]

theorem translate_zero (h : Spin.Supported S 0 X) : translate θ 0 X = X := by
  have he := translate_add θ 0 0 h
  simp only [zero_add,translate] at he
  have hp := congrArg (Flow.pull (star (shiftOp θ 0))) he
  rw [pull_conjugate (shift_isometry ..),pull_conjugate (shift_isometry ..)] at hp
  exact hp
end

end FCI.Bose.Canonical.Arc
