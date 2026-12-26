module

public import FCI.ResolventSignal

/-!
# An error of one quarter suffices to control local compressed eigenvalue spread
-/

@[expose] public section
noncomputable section
open Real Finset Module MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Flow
open Cooling Level
namespace Resolution

open Fock
variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : Finset ι} {A B H : BOp ι}
    {V : Submodule ℂ (State ι)} {v w : State ι} {a b c ε η δ : ℝ}


def Weak (V : Submodule ℂ (State ι)) (S : Finset ι) : Prop :=
  ∀ A : BOp ι, Supported S 0 A → ‖A‖ ≤ 1 → ∀ v ∈ V, ‖v‖ = 1 → ∀ w ∈ V, ‖w‖ = 1 →
    Cooling.val A v - Cooling.val A w ≤ 1/4

theorem residual (hv : v ∈ V) (hn : ‖v‖ = 1)
    (ha : V.starProjection (A v) = (a:ℂ) • v) : ‖centered A a v‖ ≤ ‖leak V A‖ := by
  have he : centered A a v = leak V A v := by
    simp only [centered,sub_apply,smul_apply,one_apply_eq_self,leak,mul_apply_eq_comp,
      Submodule.starProjection_orthogonal_val,Submodule.starProjection_eq_self_iff.mpr hv,ha]
  rw [he]
  exact ((leak V A).le_opNorm v).trans_eq (by rw [hn,mul_one])

theorem Weak.spread (h : Weak V S) (hs : Supported S 0 A) (ht : star A = A)
    (hp : 0 < ε) (he : ‖leak V A‖ ≤ ε)
    (hv : v ∈ V) (hn : ‖v‖ = 1) (ha : V.starProjection (A v) = (a:ℂ) • v)
    (hw : w ∈ V) (hm : ‖w‖ = 1) (hb : V.starProjection (A w) = (b:ℂ) • w) :
    |b-a| ≤ 18*ε := by
  have hd : Supported S 0 (pencil A a (4*ε)) :=
    ((Supported.one S).smul _).add ((hs.sub ((Supported.one S).smul _)).smul _)
  have hk : 0 < 4*ε := by positivity
  obtain ⟨B,hB,hl,hr⟩ := supported_inverse hd hk (pencil_coercive ht a (4*ε))
  have he' : ‖leak V A‖ ≤ 4*ε/4 := he.trans_eq (by ring)
  have hi := near_signal hl hk hr hn ((residual hv hn ha).trans he')
  have hj := h B hB hl v hv hn w hw hm
  exact (far_signal hl hk hr hm ((residual hw hm hb).trans he') (by linarith)).trans_eq (by ring)

theorem Weak.scalar (h : Weak V S) (hd : 0 < finrank ℂ V)
    (hs : Supported S 0 A) (ht : star A = A) (hp : 0 < ε) (he : ‖leak V A‖ ≤ ε) :
    ∃ a : ℝ, ‖block V A a‖ ≤ 18*ε := by
  have ha := compress_symm V (to_symm ht)
  let i : Fin (finrank ℂ V) := ⟨0,hd⟩
  let u := ha.eigenvectorBasis rfl i
  have hl : V.starProjection (A u.val) = (ha.eigenvalues rfl i:ℂ) • u.val :=
    congrArg Subtype.val (ha.apply_eigenvectorBasis rfl i)
  refine ⟨ha.eigenvalues rfl i,block_bound ht (by positivity) ?_⟩
  intro v hv hn b hb
  exact h.spread hs ht hp he u.property ((ha.eigenvectorBasis rfl).norm_eq_one i) hl hv hn hb

end Resolution
end FCI.Flow
