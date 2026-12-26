module

public import FCI.TileVector
public import FCI.Polarized
public import FCI.Enveloped

/-!
# Polarized translations of charge-q entire sections

The center displacement is independent on the two sides of the inner
product. The equality holds on the original torus, without an image error.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open _root_.FCI.Frame

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

structure Charged (L H : ℕ) (t : Twist) (q : ℕ) (f : ℂ → E) : Prop where
  entire : Differentiable ℂ f
  move : ∀ x j, f (x+periods L H j) = (twistFactor t L H j x)^q • f x

def viewed (q : ℕ) (f : ℂ → E) (s x : ℂ) := shiftAmp x s ^ q • f (x+s)
def cm (L H q : ℕ) (f : ℂ → E) (s : ℂ) := pack L H (viewed q f s)

variable {L H q : ℕ} {t : Twist} {f g : ℂ → E}

theorem viewed_origin (q : ℕ) (f : ℂ → E) (x : ℂ) :
    viewed q f 0 x = (envelopeAt x:ℂ)^q • f x := by simp [viewed,shiftAmp_eq]

theorem amplitude_sq (x s : ℂ) :
    ‖shiftAmp x s‖^2 = exp (‖s‖^2) * envelopeAt (x+s)^2 := by
  rw [shiftAmp,Complex.norm_exp,envelopeAt,← exp_nat_mul,← exp_nat_mul,← exp_add,
    Complex.sq_norm (x+s),Complex.normSq_add,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
  congr 1
  simp only [Complex.sub_re,Complex.neg_re,Complex.mul_re,Complex.div_ofNat_re,
    Complex.conj_re,Complex.conj_im,Complex.neg_im,Complex.ofReal_re]
  push_cast
  ring

theorem amplitude_diag (x s : ℂ) (q : ℕ) :
    conj (shiftAmp x s ^ q) * shiftAmp x s ^ q =
      Complex.exp ((q:ℂ)*conj s*s) *
        (conj ((envelopeAt (x+s):ℂ)^q) * (envelopeAt (x+s):ℂ)^q) := by
  rw [Complex.conj_mul',Complex.conj_mul',norm_pow,norm_pow,← Complex.ofReal_pow,
    ← Complex.ofReal_pow,pow_right_comm (‖shiftAmp x s‖) q 2,amplitude_sq,mul_pow,
    Complex.norm_real,Real.norm_eq_abs,pow_right_comm (|envelopeAt (x+s)|) q 2,
    mul_assoc (q:ℂ),Complex.conj_mul']
  simp only [← exp_nat_mul,Complex.ofReal_exp,Complex.ofReal_mul,
    Complex.ofReal_natCast,sq_abs,Complex.ofReal_pow]

theorem viewed_inner (q : ℕ) (f g : ℂ → E) (x s : ℂ) :
    ⟪viewed q f s x,viewed q g s x⟫_ℂ =
      Complex.exp ((q:ℂ)*conj s*s) * ⟪viewed q f 0 (x+s),viewed q g 0 (x+s)⟫_ℂ := by
  rw [viewed_origin,viewed_origin,viewed,viewed,inner_smul_left,inner_smul_right,
    inner_smul_left,inner_smul_right,← mul_assoc,amplitude_diag]
  ring

theorem viewed_joint (q : ℕ) (hf : Continuous f) : Continuous (Function.uncurry (viewed q f)) := by
  change Continuous (fun p : ℂ × ℂ => shiftAmp p.2 p.1 ^ q • f (p.2+p.1))
  unfold shiftAmp
  fun_prop

theorem viewed_cont (q : ℕ) (hf : Continuous f) (s : ℂ) : Continuous (viewed q f s) :=
  (viewed_joint q hf).comp (continuous_const.prodMk continuous_id)

theorem viewed_diff (q : ℕ) (hf : Differentiable ℂ f) (x : ℂ) :
    Differentiable ℂ (fun s => viewed q f s x) :=
  ((amp_diff x).pow q).smul (hf.comp (differentiable_id.const_add x))

theorem cm_diff [CompleteSpace E] (L H q : ℕ) (hf : Differentiable ℂ f) :
    Differentiable ℂ (cm L H q f) :=
  pack_diff L H (viewed_joint q hf.continuous) (viewed_diff q hf)

namespace Charged

theorem normalized_move (hf : Charged L H t q f) (x : ℂ) (j : Site) :
    viewed q f 0 (x+periods L H j) = windPhase L H t j x ^ q • viewed q f 0 x := by
  rw [viewed_origin,viewed_origin,hf.move,← mul_smul,← mul_smul,← mul_pow,← mul_pow,windPhase,
    div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (env_pos x).ne')]

theorem periodic (hf : Charged L H t q f) (hg : Charged L H t q g) (x : ℂ) (j : Site) :
    ⟪viewed q f 0 (x+periods L H j),viewed q g 0 (x+periods L H j)⟫_ℂ =
    ⟪viewed q f 0 x,viewed q g 0 x⟫_ℂ := by
  rw [hf.normalized_move,hg.normalized_move,inner_smul_left,inner_smul_right,← mul_assoc,
    Complex.conj_mul',norm_pow,wind_norm]
  norm_num

variable [NeZero L] [NeZero H]

theorem diagonal (hf : Charged L H t q f) (hg : Charged L H t q g) (s : ℂ) :
    ⟪cm L H q f s,cm L H q g s⟫_ℂ =
      Complex.exp ((q:ℂ)*conj s*s) * ⟪cm L H q f 0,cm L H q g 0⟫_ℂ := by
  simp only [cm,pack_inner L H (viewed_cont q hf.entire.continuous _)
    (viewed_cont q hg.entire.continuous _)]
  conv_lhs => arg 2; ext x; rw [viewed_inner]
  rw [integral_const_mul,tile_shift L H (f := fun x => ⟪viewed q f 0 x,viewed q g 0 x⟫_ℂ)
    (hf.periodic hg) s]

theorem polarized [CompleteSpace E] (hf : Charged L H t q f) (hg : Charged L H t q g)
    (s r : ℂ) : ⟪cm L H q f s,cm L H q g r⟫_ℂ =
      Complex.exp ((q:ℂ)*conj s*r) * ⟪cm L H q f 0,cm L H q g 0⟫_ℂ :=
  Hol.polarize (cm_diff L H q hf.entire) (cm_diff L H q hg.entire) (hf.diagonal hg) s r

end Charged
end FCI.Box
