module

public import FCI.Bose.Cap.Restrict

/-!
# Transport of the compressed operator and both hits to fixed dimension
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
variable {σ : Type} [Fintype σ] {D : σ → Word ι → ℂ} {A : Ket ι K → Ket ι K}
    {T : ℝ} {d : σ → ι → Bool}

def gramOp (J : σ → Act ι K) : Act ι K :=
  ∑ z, (LinearMap.adjoint (J z)).comp (J z)

theorem gram_ip (J : σ → Act ι K) (v w : Ket ι K) :
    ip w (gramOp J v) = ∑ z, ip (J z w) (J z v) := by
  rw [gramOp,LinearMap.sum_apply,ip_sum']
  exact sum_congr rfl fun z _ => by rw [ip,LinearMap.comp_apply,LinearMap.adjoint_inner_right]; rfl

theorem gram_diag (J : σ → Act ι K) (v : Ket ι K) :
    ip v (gramOp J v) = ∑ z, ‖J z v‖^2 := by simp only [gram_ip,ip_self]

theorem Represents.form (hr : Represents D A) (a : ℝ) (hv : Limited c w) (v : Ket ι K) :
    ip w (shield c a A v) = ∑ z, ip (joint K D a z w) (joint K D a z v) := by
  rw [shield,ip,inner_add_right,hv.inner_clip,Complex.add_re,←ip,←ip,hr v w,
    deterrent,LinearMap.sum_apply,ip_sum',Fintype.sum_sum_type]
  simp only [joint,Sum.elim_inl,Sum.elim_inr,penalty_mark]

theorem Represents.project (hr : Represents D A) (a : ℝ) (h : c < K) (u : Ket ι c) :
    shield c a A (pad h.le u) = pad h.le (gramOp (joint c D a) u) := by
  refine (limited_shield h.le a A u).eq (pad_limited h.le _) h.le fun w => ?_
  rw [hr.form a (pad_limited h.le w),ip, pad_inner,←ip,gram_ip]
  refine sum_congr rfl fun z _ => ?_
  rw [pad_joint h,pad_joint h,ip,pad_inner]; rfl

theorem pad_cascade (a : ℝ) (h : c < K) (u : Ket ι c)
    (D : σ → Word ι → ℂ) (f : σ ⊕ ι → σ ⊕ ι → Bool) :
    cascade (joint K D a) f (pad h.le u) = cascade (joint c D a) f u := by
  simp only [cascade,remote,pad_joint h,pad_norm]

end FCI.Bose.Cap
