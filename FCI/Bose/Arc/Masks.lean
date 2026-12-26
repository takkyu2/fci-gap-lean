module

public import FCI.Bose.Arc.Schur

/-!
# Commuting slow masks through exponentially localized samples
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical.Arc
open Box MeasureTheory Hol
open _root_.FCI.Frame
open Matrix
variable {L H : ℕ} {t : Twist} {z w : ℂ}
open Fock (Orb Hopping)
variable {r C B s δ : ℝ} [NeZero L] [NeZero H]

abbrev Mask (L H : ℕ) := Cell L H → ℝ

def cut (p : Mask L H) : Mono L H := Matrix.diagonal (fun i => (p i.1:ℂ))
def tiny : ℝ := 1/100000
theorem tiny_pos : 0 < tiny := by unfold tiny; norm_num

structure Gentle (δ : ℝ) (p : Mask L H) : Prop where
  unit : ∀ i, |p i| ≤ 1
  lip : ∀ i j, |p i-p j| ≤ δ * sep i j

variable {A : Mono L H} {p q : Mask L H}

omit [NeZero L] [NeZero H] in
theorem cut_herm (p : Mask L H) : (cut p)ᴴ = cut p := by
  rw [cut,diagonal_conjTranspose]
  congr 1
  funext i
  simp

theorem Gentle.contract (hp : Gentle δ p) (v : Index L H → ℂ) :
    sqv (cut p *ᵥ v) ≤ sqv v := by
  rw [cut,sqv_diag (fun i : Index L H => p i.1),sqv_sum]
  refine sum_le_sum fun i _ => mul_le_of_le_one_left (sq_nonneg _) ?_
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) (hp.unit _)

omit [NeZero L] [NeZero H] in
theorem pay_linear (hr : 0 < r) (x : ℝ) :
    x * exp (-r*x) ≤ (r/2)⁻¹ * exp (-(r/2)*x) := by
  apply (le_inv_mul_iff₀ (half_pos hr)).mpr
  rw [← mul_assoc]
  calc
    _ ≤ exp (r/2*x) * exp (-r*x) :=
      mul_le_mul_of_nonneg_right (le_trans (le_add_of_nonneg_right zero_le_one)
        (Real.add_one_le_exp _)) (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring

theorem Fast.mask (h : Fast r C A) (hp : Gentle δ p) (hr : 0 < r)
    (hc : 0 ≤ C) (hd : 0 ≤ δ) :
    Fast (r/2) (δ*C*(r/2)⁻¹) (cut p*A-A*cut p) := by
  intro i j
  rw [Matrix.sub_apply,cut,diagonal_mul,mul_diagonal,mul_comm (A i j),← sub_mul,
    ← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply (mul_le_mul (hp.lip ..) (h i j) (norm_nonneg _) (mul_nonneg hd (sep_nn ..))).trans
  rw [Box.decay,Box.decay]
  convert mul_le_mul_of_nonneg_left (pay_linear hr (sep i.1 j.1)) (mul_nonneg hd hc)
    using 1 <;> ring

def Slack (r C δ : ℝ) : Prop :=
  0 < r ∧ 0 ≤ C ∧ 0 < δ ∧ rowSum (r/2) (δ*C*(r/2)⁻¹) ≤ tiny

theorem slack_exists (hr : 0 < r) (hc : 0 ≤ C) : ∃ δ, Slack r C δ := by
  let w := rowSum (r/2) (C*(r/2)⁻¹)
  have hw : 0 ≤ w := rowSum_nn (by positivity)
  refine ⟨tiny/(1+w),hr,hc,div_pos tiny_pos (by positivity),?_⟩
  change rowSum (r/2) _ ≤ _
  calc
    _ = tiny/(1+w) * w := by unfold w rowSum; ring
    _ ≤ tiny/(1+w) * (1+w) :=
      mul_le_mul_of_nonneg_left (by linarith) (div_pos tiny_pos (by positivity)).le
    _ = tiny := div_mul_cancel₀ _ (by positivity)

theorem Slack.small (hs : Slack r C δ) (h : Fast r C A) (hp : Gentle δ p)
    (v : Index L H → ℂ) :
    sqv (cut p *ᵥ (A *ᵥ v) - A *ᵥ (cut p *ᵥ v)) ≤ tiny^2 * sqv v := by
  obtain ⟨hr,hc,hd,he⟩ := hs
  rw [mulVec_mulVec,mulVec_mulVec,← sub_mulVec]
  have hu : 0 ≤ δ*C*(r/2)⁻¹ := by positivity
  exact ((h.mask hp hr hc hd.le).bound (half_pos hr) hu v).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (rowSum_nn hu) he 2) (sqv_nn _))

omit [NeZero L] [NeZero H] in
theorem two_times (A : Mono L H) (h : ∀ v, sqv (A *ᵥ v) ≤ 4*sqv v)
    (v : Index L H → ℂ) : sqv (A *ᵥ v) ≤ 2^2 * sqv v := by norm_num; exact h v

theorem Slack.mass (hs : Slack r C δ) (h : Fast r C A) (hp : Gentle δ p)
    (hu : ∀ v, sqv (A *ᵥ v) ≤ 4*sqv v) (v : Index L H → ℂ) :
    |sqv (cut p *ᵥ (A *ᵥ v)) - sqv (A *ᵥ (cut p *ᵥ v))| ≤ 4*tiny*sqv v := by
  let x := cut p *ᵥ (A *ᵥ v)
  let y := A *ᵥ (cut p *ᵥ v)
  have hx : sqv x ≤ 2^2*sqv v := (hp.contract _).trans (two_times _ hu _)
  have hy : sqv y ≤ 2^2*sqv v := (two_times _ hu _).trans
    (mul_le_mul_of_nonneg_left (hp.contract _) (by norm_num))
  have h1 := ipr_bound (sqv_nn v) (by norm_num) tiny_pos.le hx (hs.small h hp v)
  have h2 := ipr_bound (sqv_nn v) (by norm_num) tiny_pos.le hy (hs.small h hp v)
  change |sqv x - sqv y| ≤ _
  change |ipr x (x-y)| ≤ _ at h1
  change |ipr y (x-y)| ≤ _ at h2
  rw [ipr_sub,ipr_self,abs_le] at h1
  rw [ipr_sub,ipr_self,ipr_swap y x,abs_le] at h2
  rw [abs_le]
  constructor <;> linarith only [h1,h2]

end FCI.Bose.Canonical.Arc
