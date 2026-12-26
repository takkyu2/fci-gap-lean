module

public import FCI.AllTwists

/-!
# Charge cutoffs on the full Hilbert space and the cost of overfilling
-/

@[expose] public section
noncomputable section
open Finset
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Fock

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def mask (p : ℕ → Prop) [DecidablePred p] : Op ι where
  toFun ψ := WithLp.toLp 2 (fun s => if p s.card then ψ s else 0)
  map_add' ψ φ := by
    apply PiLp.ext
    intro s
    by_cases h : p s.card <;> simp [h]
  map_smul' a ψ := by
    apply PiLp.ext
    intro s
    by_cases h : p s.card <;> simp [h]

theorem mask_at (p : ℕ → Prop) [DecidablePred p] (ψ : State ι) (s : Finset ι) :
    mask p ψ s = if p s.card then ψ s else 0 := rfl

variable (p : ℕ → Prop) [DecidablePred p]

theorem mask_symm (ψ φ : State ι) : ⟪mask p ψ,φ⟫_ℂ = ⟪ψ,mask p φ⟫_ℂ := by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  refine sum_congr rfl fun s _ => ?_
  by_cases h : p s.card <;> simp [mask_at,h]

theorem mask_idem (ψ : State ι) : mask p (mask p ψ) = mask p ψ := by
  apply PiLp.ext
  intro s
  by_cases h : p s.card <;> simp [mask_at,h]

theorem mask_term (ψ : State ι) (i j : ι) :
    mask p (create i (ann j ψ)) = create i (ann j (mask p ψ)) := by
  apply PiLp.ext
  intro s
  by_cases hi : i ∈ s
  · by_cases hj : j ∈ s.erase i
    · simp [mask_at,create_at,ann_at,hi,hj]
    have hc : (insert j (s.erase i)).card = s.card := by
      rw [card_insert_of_notMem hj,card_erase_of_mem hi]
      have := card_pos.mpr ⟨i,hi⟩
      omega
    by_cases hp : p s.card <;> simp [mask_at,create_at,ann_at,hi,hj,hc,hp]
  · simp [mask_at,create_at,hi]

theorem mask_occ (ψ : State ι) (i : ι) : mask p (occ i ψ) = occ i (mask p ψ) :=
  mask_term p ψ i i

theorem mask_lift (ψ : State ι) (h : Matrix ι ι ℂ) : mask p (dΓ h ψ) = dΓ h (mask p ψ) := by
  simp only [dΓ,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,map_sum,map_smul,
    mask_term]

theorem energy_split {A : Op ι} (hm : ∀ v, mask p (A v) = A (mask p v)) (ψ : State ι) :
    energy A ψ = energy A (mask p ψ) + energy A (ψ - mask p ψ) := by
  have h : ⟪mask p ψ,A (mask p ψ)⟫_ℂ = ⟪ψ,A (mask p ψ)⟫_ℂ := by
    rw [mask_symm,hm,mask_idem]
  rw [energy,energy,energy,map_sub,inner_sub_left,inner_sub_right,inner_sub_right,h,
    mask_symm,hm, sub_self,sub_zero,Complex.sub_re]
  ring

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem mask_bare (h : Hopping X) (ψ : State (Orb X)) :
    mask p (bare h ψ) = bare h (mask p ψ) := by
  simp only [bare,LinearMap.add_apply,map_add,mask_lift,repulsion,
    LinearMap.sum_apply,LinearMap.comp_apply,map_sum,mask_occ]

theorem mask_physical (h : Hopping X) (μ : ℝ) (N : ℕ) (ψ : State (Orb X)) :
    mask p (physical h μ N ψ) = physical h μ N (mask p ψ) := by
  simp only [physical,charge,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,
    map_sub,map_smul,mask_bare,mask_lift]

def above (N : ℕ) : Op ι := mask (N < ·)

def surplus (N : ℕ) (ψ : State ι) : ℝ :=
  ∑ s : Finset ι, ((s.card-N:ℕ):ℝ) * ‖ψ s‖^2

theorem above_dense (N : ℕ) (ψ : State ι) : AtLeast N (above N ψ) := by
  intro s hs
  by_contra hn
  exact hs (by simp [above,mask_at,not_lt.mpr (not_le.mp hn).le])

theorem above_orth {N : ℕ} {φ : State ι} (h : Sector N φ) (ψ : State ι) :
    ⟪φ, above N ψ⟫_ℂ = 0 := by
  have he : above N φ = 0 := by
    apply PiLp.ext
    intro s
    by_cases hs : φ s = 0
    · simp [above,mask_at,hs]
    · simp [above,mask_at,h s hs]
  rw [above,← mask_symm,show mask (N < ·) φ = 0 from he,inner_zero_left]

theorem surplus_bound (N : ℕ) (ψ : State ι) :
    surplus N ψ ≤ (Fintype.card ι:ℝ) * ‖above N ψ‖^2 := by
  rw [surplus,PiLp.norm_sq_eq_of_L2,mul_sum]
  refine sum_le_sum fun s _ => ?_
  by_cases hs : N < s.card
  · simp only [above,mask_at,hs,ite_true]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact_mod_cast (Nat.sub_le s.card N).trans (card_le_univ s)
  · simp [above,mask_at,hs,Nat.sub_eq_zero_of_le (not_lt.mp hs)]

end FCI.Fock
