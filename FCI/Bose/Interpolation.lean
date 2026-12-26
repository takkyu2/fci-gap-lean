module

public import FCI.Bose.Section
public import FCI.Bose.Sites

/-!
# Exact reconstruction from all physical samples
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose
open Fock

open _root_.FCI.Frame
variable {L H : ℕ} {x y : ℝ} {z w u : ℂ} {i j : Site} {α β : Fin 2}

open Matrix

open Box
variable {N n : ℕ} {θ : Twist} {ψ : Space L H} {p : Orb (Cell L H)}

variable {I : Type} {t : I → ℂ} {b : I → ℕ} {a : ℂ}

variable {f g : ℂ → ℂ}

theorem Sheet.sub (hf : Sheet L H θ f) (hg : Sheet L H θ g) :
    Sheet L H θ (f-g) := by
  refine ⟨hf.entire.sub hg.entire, fun z j => ?_⟩
  rw [Pi.sub_apply,Pi.sub_apply,hf.rule,hg.rule,mul_sub]

theorem Sheet.const_mul (hf : Sheet L H θ f) (a : ℂ) :
    Sheet L H θ (fun z => a*f z) := by
  refine ⟨hf.entire.const_mul a, fun z j => ?_⟩
  rw [hf.rule,mul_left_comm]

theorem Resolves.values (ht : Resolves L H θ t (fun _ => 1))
    (hf : Sheet L H θ f) (hv : ∀ x, f (t x) = 0) : f = 0 := by
  apply ht f hf
  intro x j k hk
  change k < 1 at hk
  have : k = 0 := by omega
  rw [this,iteratedDeriv_zero,hf.rule,hv,mul_zero]

theorem Resolves.ext (ht : Resolves L H θ t (fun _ => 1))
    (hf : Sheet L H θ f) (hg : Sheet L H θ g) (hv : ∀ x, f (t x) = g (t x)) :
    f = g :=
  sub_eq_zero.mp (ht.values (hf.sub hg) fun x => sub_eq_zero.mpr (hv x))

def synth (θ : Twist) (v : Orb (Cell L H) → ℂ) (z : ℂ) := ∑ i, assay θ i z * v i

theorem synth_section (θ : Twist) (v : Orb (Cell L H) → ℂ) :
    Sheet L H θ (synth θ v) := by
  constructor
  · exact Differentiable.fun_sum fun i _ => (assay_diff θ i).mul_const _
  intro z j
  simp only [synth,offset,assay_turn,mul_assoc,mul_sum]

def values (L H : ℕ) (f : ℂ → ℂ) (p : Orb (Cell L H)) :=
  f (tile p) / scalar (loc p.1) p.2

theorem synth_samples (θ : Twist) (v : Orb (Cell L H) → ℂ) :
    values L H (synth θ v) = plane L H θ *ᵥ v := by
  funext p
  rw [values,div_eq_iff (scalar_ne _ _),mul_comm]
  simp only [synth,assay_sample,mul_assoc,← mul_sum]
  rfl

theorem synth_zero {v : Orb (Cell L H) → ℂ} (h : synth θ v = 0) :
    plane L H θ *ᵥ v = 0 := by
  rw [← synth_samples,h]
  ext p
  simp [values]

variable [NeZero L] [NeZero H]

theorem Sheet.interpolate (hf : Sheet L H θ f) :
    synth θ (values L H f) = f ∧ plane L H θ *ᵥ values L H f = values L H f := by
  have h0 : Distinct (2*L) H (fun x : Cell L H => tile (x,0)) := by
    intro x y i j h
    exact congrArg Prod.fst (tile_distinct (x := (x,0)) (y := (y,0)) h)
  obtain ⟨t,_,ht⟩ := resolves θ h0 (b := fun _ => 1) (fun _ => by decide) (by simp [Cell])
  let P := plane L H θ
  let U := LinearMap.range P.toLin'
  let A : Matrix (Cell L H) (Orb (Cell L H)) ℂ := Matrix.of fun x i => assay θ i (t x)
  let F := A.toLin'.domRestrict U
  have he (v : U) : P *ᵥ (v : Orb (Cell L H) → ℂ) = v := by
    obtain ⟨v,w,hw⟩ := v
    change P *ᵥ w = v at hw
    change P *ᵥ v = v
    rw [← hw, mulVec_mulVec,show P*P=P from (plane_proj θ).idem]
  have hi : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    have hh := ht.values (synth_section θ (v : Orb (Cell L H) → ℂ)) (fun x => congrFun hv x)
    exact Subtype.ext ((he v).symm.trans (synth_zero hh))
  have hd : finrank ℂ U = finrank ℂ (Cell L H → ℂ) := by
    rw [finrank_pi,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    exact plane_rank θ
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi
  obtain ⟨v,hv⟩ := hs (fun i => f (t i))
  have hh := ht.ext (synth_section θ v.val) hf (fun x => congrFun hv x)
  have hval : values L H f = v.val := by rw [← hh,synth_samples]; exact he v
  rw [hval]
  exact ⟨hh,he v⟩

end FCI.Bose
