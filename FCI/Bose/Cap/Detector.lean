module

public import FCI.Bose.Cap.Multiplier

/-!
# Expanding the error of a localized linear combination of losses
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Cap
open Canonical Hol
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K n : ℕ}
    {i j : ι} {v w : Ket ι K} {f : ι → ℂ}
variable {p q : Word ι} {s : Config ι K} {c : ℕ} {a : ℝ}
variable {X Y : Word ι → ℂ} {far : Bool}

def detect (K : ℕ) (X : Word ι → ℂ) := ∑ p, X p • lowerWord K p
def size (X : Word ι → ℂ) := ∑ p, ‖X p‖
def loadAt (X : Word ι → ℂ) (i : ι) := ∑ p, ‖X p‖ * touches i p

omit [DecidableEq ι] in
theorem size_nn (X : Word ι → ℂ) : 0 ≤ size X := sum_nonneg fun _ _ => norm_nonneg _

theorem load_nn (X : Word ι → ℂ) (i : ι) : 0 ≤ loadAt X i :=
  sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (touches_nn ..)

theorem detect_apply (X : Word ι → ℂ) (v : Ket ι K) :
    detect K X v = ∑ p, X p • lowerWord K p v := by
  simp only [detect,LinearMap.sum_apply,LinearMap.smul_apply]

theorem Limited.detected (hv : Limited c v) (X : Word ι → ℂ) : Limited c (detect K X v) := by
  intro s hs
  change EuclideanSpace.proj s (detect K X v) ≠ 0 at hs
  rw [detect_apply,map_sum] at hs
  obtain ⟨p,_,he⟩ := exists_ne_zero_of_sum_ne_zero hs
  exact hv.word p _ (by intro hz; rw [map_smul,show EuclideanSpace.proj s (lowerWord K p v) = 0 from hz,smul_zero] at he; contradiction)

theorem detect_norm (hc : 1 ≤ c) (hv : Limited c v) (X : Word ι → ℂ) :
    ‖detect K X v‖ ≤ size X * (c*‖v‖) := by
  rw [detect_apply,size,sum_mul]
  refine (norm_sum_le ..).trans (sum_le_sum fun p _ => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (word_bound hc hv p) (norm_nonneg _)

def form (X : Word ι → ℂ) (F : Word ι → Word ι → ℂ) :=
  ∑ p, ∑ q, (conj (X p)* X q)*F p q

theorem detect_form (X : Word ι → ℂ) (v w : Ket ι K) :
    ⟪detect K X v,detect K X w⟫_ℂ = form X fun p q =>
      ⟪lowerWord K p v,lowerWord K q w⟫_ℂ := by
  simp only [detect_apply,form,sum_inner]
  simp only [_root_.inner_sum,mul_left_comm,inner_smul_left,inner_smul_right,mul_assoc]

theorem mark_form (X : Word ι → ℂ) (v w : Ket ι K) (D : Act ι K) :
    ⟪D (detect K X v),D (detect K X w)⟫_ℂ = form X fun p q =>
      ⟪D (lowerWord K p v),D (lowerWord K q w)⟫_ℂ := by
  simp only [detect_apply,form,map_sum,map_smul,sum_inner]
  simp only [_root_.inner_sum,mul_left_comm,
    inner_smul_left,inner_smul_right,mul_assoc]

def mixedCost (a : ℝ) (c : ℕ) (far : Bool) (i : ι) (v : Ket ι K) (X : Word ι → ℂ) :=
  2*size X*loadAt X i*(tax a*radiusLoss c far)*ledger a i v

theorem mixedCost_nn (a : ℝ) (c : ℕ) (far : Bool) (i : ι) (v : Ket ι K) (X : Word ι → ℂ) :
    0 ≤ mixedCost a c far i v X := by
  have := size_nn X
  have := load_nn X i
  have := tax_nn a
  have := radiusLoss_nn c far
  have := ledger_nn a i v
  unfold mixedCost
  positivity

theorem form_error (h : Cut a c) (hv : Limited c v) (far : Bool) (i : ι) (X : Word ι → ℂ) :
    ‖form X (correction a far i v)‖ ≤ mixedCost a c far i v X := by
  let F := fun p q => ‖X p‖ * ‖X q‖ * (rebate a c far i p q * ledger a i v)
  have he : ‖form X (correction a far i v)‖ ≤ ∑ p, ∑ q, F p q := by
    refine (norm_sum_le ..).trans (sum_le_sum fun p _ =>
      (norm_sum_le ..).trans (sum_le_sum fun q _ => ?_))
    rw [norm_mul,norm_mul,Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left (correction_bound h hv far i p q) (by positivity)
  refine he.trans_eq ?_
  have hf (p q) : F p q =
      (‖X p‖ * touches i p * ‖X q‖ + ‖X p‖ * (‖X q‖ * touches i q)) *
      (tax a*radiusLoss c far)*ledger a i v := by unfold F rebate; ring
  simp only [hf,sum_add_distrib,← sum_mul,← mul_sum,mixedCost,loadAt,size]
  ring

end FCI.Bose.Cap
