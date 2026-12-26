module

public import FCI.DressedCenter

/-!
# Converting local relative bounds into a differential estimate
-/

@[expose] public section
noncomputable section
open Finset Module Real Filter Topology
namespace FCI.Box
open Fock Cooling Screen Flow

variable {L H N : ℕ} [NeZero L] [NeZero H] {t : Twist} {V : Submodule ℂ (Space L H)}
  {A B : EndC L H} {x : Cell L H} {ν a ε η m z M : ℝ}

open scoped InnerProductSpace

variable {u v : Space L H} {C : ℝ} {q : ℕ}

section
omit [NeZero L] [NeZero H]

theorem eraseBand_val (V : Submodule ℂ (Space L H)) (A : EndC L H) (v : Space L H) :
    Cooling.val (eraseBand V A) v = Cooling.val A v -
      (mean3 V A).re * ‖v‖^2 - Cooling.val (centeredPart V A) v := by
  rw [eraseBand,val_sub,val_sub]
  have he (z : ℂ) : Cooling.val (z • (1 : EndC L H)) v = z.re * ‖v‖^2 := by
    rw [Cooling.val,smul_apply,one_apply_eq_self,inner_smul_right,inner_self_eq_norm_sq_to_K]
    change (z * (‖v‖:ℂ)^2).re = _
    rw [← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  rw [he]

theorem eraseBand_error (h : Stable V A) (hu : u ∈ V) (hn : ‖u‖ = 1) (v : Space L H) :
    |Cooling.val A v - Cooling.val A u*‖v‖^2 - Cooling.val (eraseBand V A) v| ≤
      2 * ‖centeredPart V A‖ * ‖v‖^2 := by
  have he := eraseBand_val V A u
  rw [hn,one_pow,mul_one,show Cooling.val (eraseBand V A) u = 0 from by
    rw [Cooling.val,eraseBand_kills h u hu,inner_zero_right,Complex.zero_re]] at he
  have hi := val_bound (centeredPart V A) u
  rw [hn,one_pow,mul_one] at hi
  have hj : Cooling.val A u = (mean3 V A).re + Cooling.val (centeredPart V A) u :=
    by linarith only [he]
  rw [eraseBand_val,hj,show ∀ a b c d e : ℝ,
    a-(b+c)*d-(a-b*d-e) = e-c*d by intros; ring]
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_of_nonneg (sq_nonneg ‖v‖)]
  exact (add_le_add (val_bound _ _) (mul_le_mul_of_nonneg_right hi (sq_nonneg _))).trans_eq
    (by ring)

theorem sum_form (Y : Cell L H → EndC L H) (v : Space L H) :
    Cooling.val (∑ x, Y x) v = ∑ x, Cooling.val (Y x) v := by
  simp only [Cooling.val,sum_apply,inner_sum,Complex.re_sum]

end

theorem Readable.relative (h : Readable (ground L H t N) ν a ε)
    (Y : Cell L H → EndC L H)
    (hf : ∀ x, SqrtTail x 0 ν 1 M (Y x))
    (hs : ∀ x, star (Y x) = Y x)
    (hi : ∀ x, Stable (ground L H t N) (Y x))
    (hu : u ∈ ground L H t N) (hn : ‖u‖ = 1)
    (hr : ∀ v, FormBound (ground L H t N) a q v (C * Cooling.val A v))
    (hp : ∀ v, 0 ≤ Cooling.val A v)
    (hm : C * (8*M) ≤ 1/4) (he : L*(H:ℝ)*(12*M*ε) ≤ η) :
    RelativeTo u A (∑ x, Y x) η := by
  let V := ground L H t N
  let T := fun x => eraseBand V (Y x)
  have ht : Tests V a 1 (8*M) T :=
    fun x => ⟨h.tail (hf x),eraseBand_kills (hi x),eraseBand_self (hs x) V⟩
  intro v
  have hk := hr v _ _ _ ht
  rw [one_pow,mul_one,mul_right_comm] at hk
  have hl : |∑ x, Cooling.val (T x) v| ≤ Cooling.val A v / 4 :=
    hk.trans ((mul_le_mul_of_nonneg_right hm (hp v)).trans_eq (by ring))
  let F := fun x => Cooling.val (Y x) v - Cooling.val (Y x) u*‖v‖^2
  have hh (x) : |F x - Cooling.val (T x) v| ≤ 12*M*ε*‖v‖^2 := by
    refine (eraseBand_error (hi x) hu hn v).trans ?_
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (h.cost (hf x)) (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg _)).trans_eq (by ring)
  have hd : |∑ x, (F x - Cooling.val (T x) v)| ≤ η*‖v‖^2 := by
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun x _ => hh x)).trans ?_)
    rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right he (sq_nonneg _)
  rw [sum_sub_distrib] at hd
  rw [sum_form,sum_form,sum_mul,← sum_sub_distrib]
  change |∑ x, F x| ≤ _
  rw [abs_le] at hd hl ⊢
  constructor <;> linarith only [hd.1,hd.2,hl.1,hl.2]

end FCI.Box
