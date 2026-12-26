module

public import FCI.RowSquare

/-!
# Integrating a row over one physical torus
-/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open Hol _root_.FCI.Frame
open Cert (Row Block Good acc acc_congr acc_left acc_right acc_cont unitScale)

variable {α E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem patch_int (L H : ℕ) {f : ℂ → ℝ} (hf : Continuous f) :
    Integrable f (area L H) := hf.continuousOn.integrableOn_compact (compact_tile ..)

theorem ip_cont {f g : ℂ → E} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => ip (f x) (g x)) := Complex.continuous_re.comp (hf.inner hg)

theorem pack_ip (L H : ℕ) {f g : ℂ → E} (hf : Continuous f) (hg : Continuous g) :
    (∫ x, ip (f x) (g x) ∂area L H) = ip (pack L H f) (pack L H g) := by
  rw [ip,pack_inner L H hf hg]
  exact integral_re ((hf.inner (𝕜 := ℂ) hg).continuousOn.integrableOn_compact (compact_tile ..))

theorem patch_norm (L H : ℕ) {f : ℂ → E} (hf : Continuous f) :
    (∫ x, ‖f x‖^2 ∂area L H) = ‖pack L H f‖^2 := (pack_norm L H hf).symm

theorem patch_acc (L H : ℕ) (l : List α) {f : α → ℂ → ℝ} (hf : ∀ i, Continuous (f i)) :
    (∫ x, acc l (fun i => f i x) ∂area L H) = acc l (fun i => ∫ x, f i x ∂area L H) := by
  unfold acc
  exact integral_finsetSum _ (f := fun i => f (l.get i)) fun i _ => patch_int L H (hf _)

variable {L H m : ℕ} (t : Deformation) (v : Space L H) (ε : ℝ)

def quadCloud (s : ℕ) (b d : Block) := pack L H (quadKet t v s b d)

def crossed (s : ℕ) (b d : Block) :=
  pairWeight * ip (quadCloud t v s b d) (quadCloud t v s d b)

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
    pairWeight * (∫ x, rowDiag t v ε r b x ∂area L H) = blockSpend t v ε r b := by
  have h := blockKet_cont t v r.t b
  have g := triJet_cont t v r.t b.i
  unfold rowDiag blockSpend
  rw [integral_add ((patch_int L H (ip_cont h g)).const_mul _)
    ((patch_int L H (f := fun x => ‖blockKet t v r.t b x‖^2) (h.norm.pow 2)).const_mul _),integral_const_mul,integral_const_mul,
    pack_ip L H h g,blockCloud,patch_norm L H h,threeColumn,Nat.add_sub_cancel_left]

theorem rowCross_int (r : Row) :
    pairWeight * (∫ x, acc r.blocks (fun b => acc r.blocks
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
    (he : 0 ≤ ε) (hm : JetSlack m ε) {r : Row} (hr : Good r) :
    unitScale r.t * rowCross t v r ≤ Cert.ellPrice r * mContact t v +
      unitScale r.t * acc r.blocks (blockSpend t v ε r) := by
  let f := fun x => acc r.blocks (fun b => acc r.blocks (fun d => crossTest t v r.t b d x))
  let g := fun x => acc r.blocks (fun b => rowDiag t v ε r b x)
  have hf : Continuous f := acc_cont (f := fun b x => acc r.blocks
    (fun d => crossTest t v r.t b d x)) fun b _ =>
      acc_cont (f := crossTest t v r.t b) fun d _ => crossTest_cont t v _ b d
  have hg : Continuous g := acc_cont (f := rowDiag t v ε r) fun b _ => rowDiag_cont t v ε r b
  have hi := ((patch_int L H (f := fun x => ‖vJet t v r.t x‖^2) ((vJet_cont t v r.t).norm.pow 2)).const_mul ((r.ell:ℝ)^2))
  have hj := patch_int L H hg
  have hm' := integral_mono (patch_int L H hf) (hi.add hj) (row_point t hl hh he hm v hr)
  rw [Pi.add_def,integral_add hi hj,integral_const_mul] at hm'
  have hc : 0 < pairWeight := by unfold pairWeight; positivity
  have ht := mul_le_mul_of_nonneg_left hm' hc.le
  unfold f g at ht
  rw [rowCross_int,mul_add,mul_left_comm pairWeight,patch_norm L H (vJet_cont t v r.t),
    vJet_mass,patch_acc L H _ (rowDiag_cont t v ε r),acc_left] at ht
  simp only [rowDiag_int] at ht
  refine (mul_le_mul_of_nonneg_left ht (Cert.unitScale_pos _).le).trans_eq ?_
  rw [mul_add]
  congr 1
  rw [unitScale,Cert.ellPrice]
  have h : (r.t.factorial:ℝ) ≠ 0 := by positivity
  field_simp

end FCI.Box
