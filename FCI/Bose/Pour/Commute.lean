module

public import FCI.Bose.Pour.Chain

/-!
# Commuting products through the adjoint without a scalar commutator
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Pour
open Fock
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {M d : ℝ} {fs ds : List (ι → ℂ)} {f : ι → ℂ} {B : Finset ι}

def meet (f g : ι → ℂ) := ∑ i, ‖f i‖ * ‖g i‖

theorem flip_norm (i : ι) (v : State ι) : ‖v - (2:ℂ) • occ i v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  apply sum_congr rfl
  intro s _
  by_cases h : i ∈ s <;> simp [occ_at,h,two_mul]

theorem row_adjoint {g : ι → ℂ} (h : meet f g ≤ d) (v : State ι) :
    ‖Bose.row f (LinearMap.adjoint (Bose.row g) v) -
      LinearMap.adjoint (Bose.row g) (Bose.row f v)‖ ≤ d * ‖v‖ := by
  rw [row_commutator,add_sub_cancel_left]
  apply (norm_sum_le ..).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  unfold meet
  rw [sum_mul]
  exact sum_le_sum fun i _ => by rw [norm_smul,norm_mul,Complex.norm_conj,flip_norm]

theorem row_across (hm : 1 ≤ M) (hd : 0 ≤ d) (ha : boundedRows M ds)
    (hu : ∀ g ∈ ds, meet f g ≤ d) (v : State ι) :
    ‖Bose.row f (LinearMap.adjoint (chain ds) v) -
      LinearMap.adjoint (chain ds) (Bose.row f v)‖ ≤ wordPrice M ds.length * d * ‖v‖ := by
  have hp := zero_le_one.trans hm
  induction ds generalizing v with
  | nil => simp [chain,wordPrice]
  | cons g ds ih =>
    let u := LinearMap.adjoint (Bose.row g) v
    have he : ‖u‖ ≤ M*‖v‖ := adj_bound (row_l1 ha.head) _
    have ht := (ih ha.tail (fun k hk => hu k (List.mem_cons_of_mem _ hk)) u).trans
      (mul_le_mul_of_nonneg_left he (mul_nonneg (price_nn _ hp) hd))
    have hw := row_adjoint (hu g (by simp)) v
    rw [chain,LinearMap.adjoint_comp,LinearMap.comp_apply,LinearMap.comp_apply,List.length_cons]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (LinearMap.adjoint (chain ds) (Bose.row f u)) _).trans
    rw [← map_sub]
    have hs := (chain_adj ha.tail hp _).trans
      (mul_le_mul_of_nonneg_left hw (pow_nonneg hp ds.length))
    apply (add_le_add ht hs).trans
    linarith only [price_succ hm ds.length d ‖v‖ hd (norm_nonneg _)]

theorem chain_across (hm : 1 ≤ M) (hd : 0 ≤ d) (ha : boundedRows M fs)
    (hb : boundedRows M ds) (hu : ∀ f ∈ fs, ∀ g ∈ ds, meet f g ≤ d) (v : State ι) :
    ‖chain fs (LinearMap.adjoint (chain ds) v) -
      LinearMap.adjoint (chain ds) (chain fs v)‖ ≤
      wordPrice M fs.length * (wordPrice M ds.length * d) * ‖v‖ := by
  have hp := zero_le_one.trans hm
  induction fs with
  | nil => simp [chain,wordPrice]
  | cons f fs ih =>
    let K := wordPrice M ds.length * d
    have hk : 0 ≤ K := mul_nonneg (price_nn _ hp) hd
    let u := chain fs v
    have h₁ := ih ha.tail (fun w hw => hu w (List.mem_cons_of_mem _ hw))
    have h₂ := row_across hm hd hb (hu f (by simp)) u
    rw [chain,LinearMap.comp_apply,LinearMap.comp_apply,List.length_cons]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (Bose.row f (LinearMap.adjoint (chain ds) u)) _).trans
    rw [← map_sub]
    have h₃ := (row_l1 ha.head _).trans (mul_le_mul_of_nonneg_left h₁ hp)
    apply (add_le_add h₃ (h₂.trans (mul_le_mul_of_nonneg_left
      (chain_norm ha.tail hp v) hk))).trans
    exact price_succ hm _ _ _ hk (norm_nonneg _)

end FCI.Bose.Pour
