module

public import FCI.NearMiss

/-!
# Squared miss probability with two separate costs
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.Fock

theorem sq_change {V : Type*} [SeminormedAddCommGroup V] (x y : V) :
    |‖x‖^2 - ‖y‖^2| ≤ ‖x-y‖ * (‖x‖+‖y‖) := by
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _) (by positivity)

theorem move_cost {V : Type*} [SeminormedAddCommGroup V] {x y : V}
    {a b u h : ℝ} (hb : 0 ≤ b) (hu : 0 ≤ u) (hh : h ∈ Set.Icc (0:ℝ) 2)
    (hy : ‖y‖ ≤ a) (he : ‖x-y‖ ≤ u*h*b) :
    |‖x‖^2 - ‖y‖^2| ≤ (u*(2*u+1)) * h * (a^2+b^2) := by
  have ht := hh.1
  have hl : ‖x‖+‖y‖ ≤ 2*a+2*u*b := by
    linarith only [norm_le_norm_sub_add x y,hy,he,mul_le_mul_of_nonneg_right hh.2
      (mul_nonneg hu hb)]
  apply (sq_change _ _).trans
  apply (mul_le_mul he hl (by positivity) (by positivity)).trans
  have h' : b*(2*a+2*u*b) ≤ (2*u+1)*(a^2+b^2) := by
    linarith only [sq_nonneg (a-b),mul_nonneg hu (sq_nonneg a)]
  linarith only [mul_le_mul_of_nonneg_left h' (mul_nonneg hu ht)]

def slip (M B : ℝ) := wordPrice M 4 * (wordPrice M 4 * B)
def missPrice (M B : ℝ) := slip M B * (2*slip M B + 1)

theorem slip_nn {M B : ℝ} (hm : 0 ≤ M) (hb : 0 ≤ B) : 0 ≤ slip M B :=
  mul_nonneg (price_nn _ hm) (mul_nonneg (price_nn _ hm) hb)

theorem missPrice_nn {M B : ℝ} (hm : 0 ≤ M) (hb : 0 ≤ B) : 0 ≤ missPrice M B := by
  have := slip_nn hm hb
  unfold missPrice
  positivity

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {M B d c τ : ℝ} {fs ds : List (ι → ℂ)}

theorem miss_square (hm : 1 ≤ M) (hb : 0 ≤ B) (hd : d ∈ Set.Icc (0:ℝ) 2)
    (ha : boundedRows M fs) (h : boundedRows M ds)
    (h₁ : fs.length ≤ 4) (h₂ : ds.length ≤ 4)
    (hc : c ∈ Set.Icc (0:ℝ) 1) (ht : 0 ≤ τ) (he : CompleteTest (word ds) c τ)
    (hu : ∀ f ∈ fs, ∀ g ∈ ds, ‖overlap f g‖ ≤ B*d) (v : State ι) :
    |‖word fs (miss (word ds) c v)‖^2 - ‖miss (word ds) c (word fs v)‖^2| ≤
      missPrice M B * d * (‖word fs v‖^2 + ‖word ds v‖^2) := by
  have hp := zero_le_one.trans hm
  apply move_cost (norm_nonneg _) (slip_nn hp hb) hd (he.contract ht _)
  apply (miss_word hm (mul_nonneg hb hd.1) h hc.1 ha hu v).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [slip,mul_assoc (wordPrice M 4) _ d,mul_assoc (wordPrice M 4) B d]
  have hs := price_nn ds.length hp
  have hx := hc.1
  have hh := hd.1
  apply mul_le_mul (price_bound hm h₁) _ (by positivity) (price_nn _ hp)
  exact mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_left hs hc.2).trans (price_bound hm h₂)) (mul_nonneg hb hh)

end FCI.Fock
