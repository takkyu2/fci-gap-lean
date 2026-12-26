module

public import FCI.Bose.Spin.LocalPieces
public import FCI.ReadPath

/-!
# Subtracting the scalar and the traceless compression on the doublet
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Box Fock Cooling Screen Flow

section
variable {L H N : ℕ} [NeZero L] [NeZero H] {t : Twist} {V : Submodule ℂ (Space L H)}
  {A B : EndC L H} {x : Cell L H} {ν a ε η m z M : ℝ}

section
omit [NeZero L] [NeZero H]

theorem centered_difference (V : Submodule ℂ (Space L H)) (A B : EndC L H) :
    centeredPart V A - centeredPart V B = centeredPart V (A-B) := by
  have he : mean2 V (A-B) = mean2 V A - mean2 V B := by
    rw [mean2_sum,mean2_sum,mean2_sum]
    simp only [sub_apply,inner_sub_right,sum_sub_distrib,mul_sub]
  rw [centeredPart,centeredPart,centeredPart,he,sub_smul,mul_sub,sub_mul]
  abel

theorem centered_norm (hr : finrank ℂ V = 2) (A : EndC L H) :
    ‖centeredPart V A‖ ≤ 2*‖A‖ := by
  rw [centeredPart,two_mul]
  refine (norm_sub_le ..).trans (add_le_add (projection_sandwich V A) ?_)
  rw [norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (proj_norm V)).trans (mean2_bound hr A)

def eraseBand (V : Submodule ℂ (Space L H)) (A : EndC L H) :=
  A - mean2 V A • 1 - centeredPart V A

theorem eraseBand_kills (h : Stable V A) : Kills V (eraseBand V A) := by
  intro v hv
  simp only [eraseBand,centeredPart,sub_apply,smul_apply,one_apply_eq_self,mul_apply_eq_comp,
    Submodule.starProjection_eq_self_iff.mpr hv,Submodule.starProjection_eq_self_iff.mpr (h v hv),
    sub_self]

theorem eraseBand_self (ha : star A = A) (V : Submodule ℂ (Space L H)) :
    star (eraseBand V A) = eraseBand V A := by
  rw [eraseBand,star_sub (A - mean2 V A • 1) (centeredPart V A),
    star_sub A (mean2 V A • 1),star_smul,star_one,mean2_self ha,ha,Spin.centered_self ha]

end

structure Readable (V : Submodule ℂ (Space L H)) (ν a ε : ℝ) : Prop where
  rank : finrank ℂ V = 2
  pos : 0 < a
  slower : a ≤ ν
  tiny : ε ≤ attenuation a (√(2*(L+(H:ℝ))))
  scope : ∃ z ≥ (1:ℝ), attenuation ν (z-1) ≤ ε ∧ Blind V (z^2) ε

namespace Readable
variable (h : Readable (Bose.ground L H t N) ν a ε)
include h

theorem nn : 0 ≤ ε := by
  obtain ⟨z,_,hz,_⟩ := h.scope
  exact (attenuation_pos ..).le.trans hz

theorem cost (ha : SqrtTail x 0 ν 1 M A) : ‖centeredPart (Bose.ground L H t N) A‖ ≤ 6*M*ε := by
  let V := Bose.ground L H t N
  obtain ⟨z,hz,he,hb⟩ := h.scope
  obtain ⟨Y,hy,hi,hj⟩ := ha.bounded hz
  have ht := hb.operator h.nn hy.mem
  have hu := (centered_norm h.rank (A-Y)).trans (mul_le_mul_of_nonneg_left
    (hj.trans (mul_le_mul_of_nonneg_left he ha.nn)) (by norm_num))
  rw [← centered_difference] at hu
  have hf := ht.trans (mul_le_mul_of_nonneg_left hi (mul_nonneg (by norm_num) h.nn))
  linarith only [hu,hf,norm_le_norm_sub_add (centeredPart V A) (centeredPart V Y)]

theorem tail (ha : SqrtTail x 0 ν 1 M A) :
    SqrtTail x 0 a 1 (8*M) (eraseBand (Bose.ground L H t N) A) := by
  let V := Bose.ground L H t N
  have hn := ha.nn
  have hi : SqrtTail x 0 a 1 1 (1:EndC L H) :=
    .of_support h.pos le_rfl (.one _) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      fun v => by rw [one_apply_eq_self,one_mul])
  have hs := (hi.smul (mean2 V A)).mono le_rfl (show ‖mean2 V A‖*1 ≤ M by
    rw [mul_one]; exact (mean2_bound h.rank A).trans ha.norm)
  have ht := SqrtTail.tiny h.pos (le_refl (1:ℝ)) (by positivity : 0 ≤ 6*M)
    (centered_supported ha.global.conserves N t)
    ((h.cost ha).trans (mul_le_mul_of_nonneg_left h.tiny (by positivity))) x
  exact (((ha.slower h.pos h.slower).sub hs).sub ht).mono le_rfl (by linarith)

end Readable
end

section
variable {L H N : ℕ} [NeZero L] [NeZero H] {t : Twist} {V : Submodule ℂ (Space L H)}
  {A B : EndC L H} {x : Cell L H} {ν a ε η m z M : ℝ}

open scoped InnerProductSpace

variable {u v : Space L H} {C : ℝ} {q : ℕ}

section
omit [NeZero L] [NeZero H]

theorem eraseBand_val (V : Submodule ℂ (Space L H)) (A : EndC L H) (v : Space L H) :
    Cooling.val (eraseBand V A) v = Cooling.val A v -
      (mean2 V A).re * ‖v‖^2 - Cooling.val (centeredPart V A) v := by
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
  have hj : Cooling.val A u = (mean2 V A).re + Cooling.val (centeredPart V A) u :=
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

theorem Readable.relative (h : Readable (Bose.ground L H t N) ν a ε)
    (Y : Cell L H → EndC L H)
    (hf : ∀ x, SqrtTail x 0 ν 1 M (Y x))
    (hs : ∀ x, star (Y x) = Y x)
    (hi : ∀ x, Stable (Bose.ground L H t N) (Y x))
    (hu : u ∈ Bose.ground L H t N) (hn : ‖u‖ = 1)
    (hr : ∀ v, FormBound (Bose.ground L H t N) a q v (C * Cooling.val A v))
    (hp : ∀ v, 0 ≤ Cooling.val A v)
    (hm : C * (8*M) ≤ 1/4) (he : L*(H:ℝ)*(12*M*ε) ≤ η) :
    RelativeTo u A (∑ x, Y x) η := by
  let V := Bose.ground L H t N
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
end

end FCI.Bose.Spin
