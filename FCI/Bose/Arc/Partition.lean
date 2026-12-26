module

public import FCI.Bose.Arc.Masks

/-!
# Accuracy of the physical metric after a partition into two layers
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
variable {p q : Mask L H} {A : Mono L H} {u : ℂ} {η : Twist}

structure Balanced (δ : ℝ) (p q : Mask L H) : Prop where
  first : Gentle δ p
  next : Gentle δ q
  pair : ∀ i, |p i ^ 2 + q i ^ 2 - 1| ≤ tiny

omit [NeZero L] [NeZero H] in
theorem sqv_sub_one (p q : Mask L H) :
    cut p * cut p + cut q * cut q - 1 = cut (fun i => p i ^ 2 + q i ^ 2 - 1) := by
  apply Matrix.ext
  intro i j
  by_cases he : i = j <;> simp [cut,diagonal_mul_diagonal,he,sq]

theorem Balanced.residual (hp : Balanced δ p q) (v : Index L H → ℂ) :
    sqv ((cut p * cut p + cut q * cut q - 1) *ᵥ v) ≤ tiny^2 * sqv v := by
  rw [sqv_sub_one,cut,sqv_diag (fun i : Index L H => p i.1 ^ 2 + q i.1 ^ 2 - 1),sqv_sum,mul_sum]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hp.pair _) 2

theorem Slack.one (hs : Slack r C δ) (h : Fast r C A) (hp : Gentle δ p)
    (v : Index L H → ℂ) :
    |ipr ((cut p * cut p) *ᵥ v) (A *ᵥ v) - quad A (cut p *ᵥ v)| ≤ tiny*sqv v := by
  have hv : sqv (cut p *ᵥ v) ≤ 1^2 * sqv v := by simpa using hp.contract v
  have ha := ipr_bound (sqv_nn v) (by norm_num) tiny_pos.le hv (hs.small h hp v)
  rw [ipr_sub,one_mul] at ha
  have he : ipr ((cut p * cut p) *ᵥ v) (A *ᵥ v) =
      ipr (cut p *ᵥ v) (cut p *ᵥ (A *ᵥ v)) := by
    rw [ipr,← mulVec_mulVec,star_mulVec,cut_herm,← dotProduct_mulVec,ipr]
  rw [he]
  exact ha

theorem Slack.twice (hs : Slack r C δ) (h : Fast r C A) (hp : Balanced δ p q)
    (hu : ∀ v, sqv (A *ᵥ v) ≤ 4*sqv v) (v : Index L H → ℂ) :
    |quad A (cut p *ᵥ v) + quad A (cut q *ᵥ v) - quad A v| ≤ 4*tiny*sqv v := by
  have h1 := hs.one h hp.first v
  have h2 := hs.one h hp.next v
  have h3 := ipr_bound (sqv_nn v) tiny_pos.le (by norm_num) (hp.residual v) (two_times A hu v)
  rw [sub_mulVec,add_mulVec,one_mulVec,ipr,star_sub,star_add,sub_dotProduct,add_dotProduct,
    Complex.sub_re,Complex.add_re] at h3
  unfold ipr quad at *
  rw [abs_le] at *
  constructor <;> linarith only [h1,h2,h3]

def Law (t : Twist) (A : Mono L H) : Prop :=
  ∀ v, a₀*quad (density L H t) v ≤ sqv (A *ᵥ v) ∧
    sqv (A *ᵥ v) ≤ a₁*quad (density L H t) v

theorem density_rule (L H : ℕ) [NeZero L] [NeZero H] (t : Twist) :
    Law t (density L H t) := fun v => (density_law t v).2.2

theorem Law.bdd (h : Law t A) (v : Index L H → ℂ) :
    sqv (A *ᵥ v) ≤ 4 * sqv v := by
  have he := h v
  have hh := density_law t v
  unfold a₀ a₁ at he hh
  linarith only [he,hh,sqv_le (plane_proj t) v,sqv_nn v]

structure Covered (t : Twist) (X : Lift L H) : Prop where
  lower : ∀ v, reserve * quad (density L H t) v ≤ sqv ((X * density L H t) *ᵥ v)
  upper : ∀ v, sqv ((X * density L H t) *ᵥ v) ≤ ceiling * quad (density L H t) v

theorem Slack.mix (hs : Slack r C δ) (h : Fast r C (density L H t)) (g : Fast r C A)
    (ha : Law t A) (hp : Balanced δ p q)
    (v : Index L H → ℂ) (hv : Bose.plane L H t *ᵥ v = v) :
    let m := sqv (cut p *ᵥ (density L H t *ᵥ v)) + sqv (cut q *ᵥ (A *ᵥ v))
    reserve * quad (density L H t) v ≤ m ∧ m ≤ ceiling * quad (density L H t) v := by
  have hk := density_rule L H t
  have hh := (density_law t v).1
  rw [hv] at hh
  have h1 := hs.mass h hp.first hk.bdd v
  have h2 := hs.mass g hp.next ha.bdd v
  have h3 := hs.twice h hp hk.bdd v
  have h4 := hk (cut p *ᵥ v)
  have h5 := ha (cut q *ᵥ v)
  rw [abs_le] at h1 h2 h3
  unfold a₀ at hh
  unfold a₀ a₁ at h4 h5
  unfold tiny at h1 h2 h3
  dsimp only
  unfold reserve ceiling
  constructor <;> linarith only [h1,h2,h3,h4,h5,hh,sqv_nn v]

end FCI.Bose.Canonical.Arc
