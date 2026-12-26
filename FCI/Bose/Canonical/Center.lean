module

public import FCI.Bose.Canonical.Pack

/-!
# Independent center translations in both torus factors
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical
open Box MeasureTheory
open _root_.FCI.Frame
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

structure Charged (L H : ℕ) (t : Twist) (q : ℕ) (f : ℂ → E) : Prop where
  entire : Differentiable ℂ f
  move : ∀ x j, f (x+wind L H j) = (mult t L H j x)^q • f x

def cm (L H q : ℕ) (f : ℂ → E) (s : ℂ) := pack L H (viewed q f s)

variable {L H q : ℕ} {t : Twist} {f g : ℂ → E}

theorem cm_diff [CompleteSpace E] (L H q : ℕ) (hf : Differentiable ℂ f) :
    Differentiable ℂ (cm L H q f) :=
  pack_diff L H (viewed_joint q hf.continuous) (viewed_diff q hf)

namespace Charged

theorem normalized_move (hf : Charged L H t q f) (x : ℂ) (j : Site) :
    viewed q f 0 (x+wind L H j) = windPhase L H t j x ^ q • viewed q f 0 x := by
  rw [viewed_origin,viewed_origin,hf.move,← mul_smul,← mul_smul,← mul_pow,← mul_pow,windPhase,
    div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (env_pos x).ne')]

theorem periodic (hf : Charged L H t q f) (hg : Charged L H t q g) (x : ℂ) (j : Site) :
    ⟪viewed q f 0 (x+wind L H j),viewed q g 0 (x+wind L H j)⟫_ℂ =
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
  rw [integral_const_mul]
  congr 1
  let h := fun x => ⟪viewed q f 0 (small x),viewed q g 0 (small x)⟫_ℂ
  have he (x : ℂ) (j : Site) : h (x+periods (2*L) H j) = h x := by
    unfold h
    rw [small_add]
    exact hf.periodic hg _ j
  simpa only [dom,h,small_add,small_large] using tile_shift (2*L) H he (large s)

theorem polarized [CompleteSpace E] (hf : Charged L H t q f) (hg : Charged L H t q g)
    (s r : ℂ) : ⟪cm L H q f s,cm L H q g r⟫_ℂ =
      Complex.exp ((q:ℂ)*conj s*r) * ⟪cm L H q f 0,cm L H q g 0⟫_ℂ :=
  Hol.polarize (cm_diff L H q hf.entire) (cm_diff L H q hg.entire) (hf.diagonal hg) s r

end Charged

end FCI.Bose.Canonical
