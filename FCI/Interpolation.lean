module

public import FCI.Upper

/-!
# Exact interpolation in the physical lower band

We find M points determining scalar sections and construct the dual
physical columns. No bound on the conditioning of these columns is used.
-/

@[expose] public section
noncomputable section
open Matrix Finset Module
namespace FCI.Box
open _root_.FCI.Frame Fock Jets

variable {L H : ℕ} {θ : Twist} {α : Type} {t : α → ℂ} {f g : ℂ → ℂ}

theorem Section.sub (hf : Section L H θ f) (hg : Section L H θ g) :
    Section L H θ (f-g) := by
  refine ⟨hf.entire.sub hg.entire, fun z j => ?_⟩
  rw [Pi.sub_apply,Pi.sub_apply,hf.rule,hg.rule,mul_sub]

theorem Section.const_mul (hf : Section L H θ f) (a : ℂ) :
    Section L H θ (fun z => a*f z) := by
  refine ⟨hf.entire.const_mul a, fun z j => ?_⟩
  rw [hf.rule,mul_left_comm]

theorem Determines.values (ht : Determines L H θ t (fun _ => 1))
    (hf : Section L H θ f) (hv : ∀ x, f (t x) = 0) : f = 0 := by
  apply ht f hf
  intro x j k hk
  change k < 1 at hk
  have : k = 0 := by omega
  rw [this,iteratedDeriv_zero,hf.rule,hv,mul_zero]

theorem Determines.ext (ht : Determines L H θ t (fun _ => 1))
    (hf : Section L H θ f) (hg : Section L H θ g) (hv : ∀ x, f (t x) = g (t x)) :
    f = g :=
  sub_eq_zero.mp (ht.values (hf.sub hg) fun x => sub_eq_zero.mpr (hv x))

def scalar (θ : Twist) (v : Orb (Cell L H) → ℂ) (z : ℂ) := ∑ i, row θ i z * v i

theorem scalar_section (θ : Twist) (v : Orb (Cell L H) → ℂ) :
    Section L H θ (scalar θ v) := by
  constructor
  · exact Differentiable.fun_sum fun i _ => (row_diff θ i).mul_const _
  intro z j
  simp only [scalar,offset,period_row,mul_assoc,mul_sum]

theorem scalar_zero {v : Orb (Cell L H) → ℂ} (h : scalar θ v = 0) :
    lower L H θ *ᵥ v = 0 := by
  funext p
  obtain ⟨x,i⟩ := p
  have hv := congrFun h (Z (loc x))
  have h0 : (lower L H θ *ᵥ v) (x,0) = 0 := by
    have he := hv
    simp only [scalar,row_zero,mul_assoc,← mul_sum,Pi.zero_apply] at he
    exact (mul_eq_zero.mp he).resolve_left (factor_ne _ _)
  fin_cases i
  · exact h0
  have hd : HasDerivAt (scalar θ v)
      (∑ i, deriv (row θ i) (Z (loc x))*v i) (Z (loc x)) :=
    HasDerivAt.fun_sum fun i _ => ((row_diff θ i _).hasDerivAt.mul_const _)
  have he := hd.deriv
  rw [h,deriv_zero] at he
  simp only [row_first,add_mul,mul_assoc,sum_add_distrib,← mul_sum] at he
  change 0 = factor (loc x) 1 * (lower L H θ *ᵥ v) (x,1) +
    _ * scalar θ v (Z (loc x)) at he
  rw [hv, Pi.zero_apply, mul_zero, add_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (factor_ne _ _)

/-- Creation columns dual to unnormalized value rows on the full Fock space. -/
structure Chart (L H : ℕ) (θ : Twist) where
  sites : Cell L H → ℂ
  unique : Determines L H θ sites (fun _ => 1)
  columns : Cell L H → Orb (Cell L H) → ℂ
  low : ∀ x, (1-lower L H θ) *ᵥ columns x = 0
  dual : ∀ x y, scalar θ (columns x) (sites y) = if y = x then 1 else 0

variable [NeZero L] [NeZero H]

theorem chart_exists (L H : ℕ) [NeZero L] [NeZero H] (θ : Twist) :
    Nonempty (Chart L H θ) := by
  obtain ⟨t,_,ht⟩ := determines θ (cells_distinct (L := L) (H := H))
    (b := fun _ => 1) (fun _ => by decide) (by simp [Cell])
  let P := lower L H θ
  let U := LinearMap.range P.toLin'
  let A : Matrix (Cell L H) (Orb (Cell L H)) ℂ := Matrix.of fun x i => row θ i (t x)
  let F := A.toLin'.domRestrict U
  have he (v : U) : P *ᵥ (v : Orb (Cell L H) → ℂ) = v := by
    obtain ⟨v,w,hw⟩ := v
    change P *ᵥ w = v at hw
    change P *ᵥ v = v
    rw [← hw, mulVec_mulVec,show P*P=P from (lower_proj θ).idem]
  have hi : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    have hh := ht.values (scalar_section θ (v : Orb (Cell L H) → ℂ)) (fun x => congrFun hv x)
    exact Subtype.ext ((he v).symm.trans (scalar_zero hh))
  have hd : finrank ℂ U = finrank ℂ (Cell L H → ℂ) := by
    rw [finrank_pi,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    exact lower_rank θ
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi
  choose B hB using fun x => hs (fun y => if y=x then 1 else 0)
  refine ⟨t,ht,fun x => (B x).val,fun x => ?_,fun x y => congrFun (hB x) y⟩
  rw [sub_mulVec,one_mulVec,he,sub_self]

end FCI.Box
