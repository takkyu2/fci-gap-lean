module

public import FCI.Bose.Cap.Fund

/-!
# Combining the canonical and onsite detector families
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

def cascade (C : σ → Act ι K) (f : σ → σ → Bool) (v : Ket ι K) :=
  ∑ z, ∑ y, remote (f z y) (C z (C y v))

def joint (K : ℕ) (D : σ → Word ι → ℂ) (a : ℝ) : σ ⊕ ι → Act ι K :=
  Sum.elim (fun z => detect K (D z)) (fun i => mark K i (gate a))

def jointFlag (f : σ → σ → Bool) (d : σ → ι → Bool) (g : ι → ι → Bool) :
    σ ⊕ ι → σ ⊕ ι → Bool :=
  Sum.elim (fun z => Sum.elim (f z) (d z)) (fun i => Sum.elim (fun z => d z i) (g i))

theorem joint_pairs (D : σ → Word ι → ℂ) (a : ℝ) (f : σ → σ → Bool) (d : σ → ι → Bool)
    (g : ι → ι → Bool) (v : Ket ι K) :
    cascade (joint K D a) (jointFlag f d g) v =
      cascade (fun z => detect K (D z)) f v + mixedPairs a D d v + highPairs a g v := by
  have hr (i : ι) (z : σ) : retained a (d z i) i v (D z) =
      remote (d z i) (detect K (D z) (mark K i (gate a) v)) +
      remote (d z i) (mark K i (gate a) (detect K (D z) v)) := by
    unfold retained remote; split <;> simp
  simp only [cascade,Fintype.sum_sum_type,joint,jointFlag,Sum.elim_inl,Sum.elim_inr,
    sum_add_distrib,mixedPairs,hr,highPairs]
  rw [sum_comm (f := fun z i => remote (d z i) (detect K (D z) (mark K i (gate a) v)))]
  ring

def shield (c : ℕ) (a : ℝ) (A : Ket ι K → Ket ι K) (v : Ket ι K) :=
  clip c (A v) + deterrent K a v

theorem Represents.joint_ip (hr : Represents D A) (hv : Limited c v) (a : ℝ) :
    ip v (shield c a A v) = ∑ z, ‖joint K D a z v‖^2 := by
  rw [shield,ip,inner_add_right,hv.inner_clip,Complex.add_re,←ip,←ip,hr v v,
    deterrent_ip,Fintype.sum_sum_type]
  simp only [joint,Sum.elim_inl,Sum.elim_inr,ip_self]

end FCI.Bose.Cap
