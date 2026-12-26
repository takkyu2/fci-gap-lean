module

public import FCI.Bose.Canonical.RowPoint

/-!
# The integrated inequality with the positive bosonic cross term
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Twist} {x y z u : ℂ}
variable {v : Full L H K}
open JetSeries Radial

variable (t : Twist) (v : Full L H K)
open Cert (Good Row Block acc acc_congr acc_left acc_right unitScale)
open Cert (acc_cont)
variable (ε : ℝ)

def quadCloud (s : ℕ) (b d : Block) := pack L H (quadKet t v s b d)

def crossed (s : ℕ) (b d : Block) :=
  weight * ip (quadCloud t v s b d) (quadCloud t v s d b)

def rowCross (r : Row) := acc r.blocks fun b => acc r.blocks (crossed t v r.t b)

def rowDiag (r : Row) (b : Block) (x : ℂ) :=
  2*r.ell*ip (blockKet t v r.t b x) (triJet t v r.t b.i x) +
    ((b.i.factorial:ℝ)⁻¹+ε) * ‖blockKet t v r.t b x‖^2

def crossTest (s : ℕ) (b d : Block) (x : ℂ) :=
  ip (quadKet t v s b d x) (quadKet t v s d b x)

theorem rowDiag_cont (r : Row) (b : Block) : Continuous (rowDiag t v ε r b) :=
  (continuous_const.mul (ip_cont (blockKet_cont t v r.t b) (triJet_cont t v r.t b.i))).add
    (continuous_const.mul ((blockKet_cont t v r.t b).norm.pow 2))

theorem crossTest_cont (s : ℕ) (b d : Block) : Continuous (crossTest t v s b d) :=
  ip_cont (quadKet_cont t v s b d) (quadKet_cont t v s d b)

theorem rowDiag_int (r : Row) (b : Block) :
    weight * (∫ x, rowDiag t v ε r b x ∂area L H) = blockSpend t v ε r b := by
  have h := blockKet_cont t v r.t b
  have g := triJet_cont t v r.t b.i
  unfold rowDiag blockSpend
  rw [integral_add ((patch_int L H (ip_cont h g)).const_mul _)
    ((patch_int L H (f := fun x => ‖blockKet t v r.t b x‖^2) (h.norm.pow 2)).const_mul _),integral_const_mul,integral_const_mul,
    pack_ip L H h g,blockCloud,patch_norm L H h,threeColumn,Nat.add_sub_cancel_left]

theorem rowCross_int (r : Row) :
    weight * (∫ x, acc r.blocks (fun b => acc r.blocks
      (fun d => crossTest t v r.t b d x)) ∂area L H) = rowCross t v r := by
  rw [patch_acc L H r.blocks (f := fun b x => acc r.blocks (fun d => crossTest t v r.t b d x))
    (fun b => acc_cont (f := crossTest t v r.t b) fun d _ => crossTest_cont t v _ b d),
    acc_left,rowCross]
  refine acc_congr fun b _ => ?_
  rw [patch_acc L H _ (crossTest_cont t v r.t b),acc_left]
  refine acc_congr fun d _ => ?_
  unfold crossed crossTest
  rw [pack_ip L H (quadKet_cont t v r.t b d) (quadKet_cont t v r.t d b)]
  rfl

theorem row_integral [NeZero L] [NeZero H] (hl : m ≤ L) (hh : m ≤ H)
    (he : 0 ≤ ε) (hm : JetSlack (m/2) ε) (hv : Below n v) (hn : n < K) {r : Row} (hr : Good r) :
    unitScale r.t * (-rowCross t v r) ≤ Cert.ellPrice r * contact t v +
      unitScale r.t * acc r.blocks (blockSpend t v ε r) := by
  let f := fun x => acc r.blocks (fun b => acc r.blocks (fun d => crossTest t v r.t b d x))
  let g := fun x => acc r.blocks (fun b => rowDiag t v ε r b x)
  have hf : Continuous f := acc_cont (f := fun b x => acc r.blocks
    (fun d => crossTest t v r.t b d x)) fun b _ =>
      acc_cont (f := crossTest t v r.t b) fun d _ => crossTest_cont t v _ b d
  have hg : Continuous g := acc_cont (f := rowDiag t v ε r) fun b _ => rowDiag_cont t v ε r b
  have hi := ((patch_int L H (f := fun x => ‖vJet t v r.t x‖^2) ((vJet_cont t v r.t).norm.pow 2)).const_mul ((r.ell:ℝ)^2))
  have hj := patch_int L H hg
  have hm' := integral_mono (patch_int L H hf).neg (hi.add hj) (row_point t hl hh he hm v hv hn hr)
  rw [Pi.neg_def,integral_neg,Pi.add_def,integral_add hi hj,integral_const_mul] at hm'
  have hc : 0 < weight := by unfold weight; positivity
  have ht := mul_le_mul_of_nonneg_left hm' hc.le
  unfold f g at ht
  rw [mul_neg,rowCross_int,mul_add,mul_left_comm weight,patch_norm L H (vJet_cont t v r.t),
    vJet_mass,patch_acc L H _ (rowDiag_cont t v ε r),acc_left] at ht
  simp only [rowDiag_int] at ht
  refine (mul_le_mul_of_nonneg_left ht (Cert.unitScale_pos _).le).trans_eq ?_
  rw [mul_add]
  congr 1
  rw [unitScale,Cert.ellPrice]
  have h : (r.t.factorial:ℝ) ≠ 0 := by positivity
  field_simp

end FCI.Bose.Canonical
