module

public import FCI.Bose.Spin.FixedGap
public import FCI.CoarseScale

/-!
# Resolvent argument for neutral local spin observables
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Cooling Fock Flow Flow.Resolution MeasureTheory Metric Radius Filtering
open Level

section
variable {b : ℝ}
variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : Finset ι} {D : BOp ι}

theorem supported_inverse (hd : Supported S 0 D) (hb : 0 < b)
    (h : ∀ v, b*‖v‖ ≤ ‖D v‖) :
    ∃ B : BOp ι, Supported S 0 B ∧ ‖B‖ ≤ 1 ∧ ∀ v, B (D v) = (b:ℂ) • v := by
  let T := Supported.space S 0
  let F : T →ₗ[ℂ] T :=
    { toFun := fun X => ⟨D*X.val,hd.mul (show Supported S 0 X.val from X.property)⟩
      map_add' := fun X Y => Subtype.ext (mul_add ..)
      map_smul' := fun a X => Subtype.ext (mul_smul_comm ..) }
  have hi : Function.Injective D := by
    intro v w hw
    have he := h (v-w)
    rw [map_sub,hw,sub_self,norm_zero] at he
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right he hb))
  have hf : Function.Injective F := by
    intro X Y he
    exact Subtype.ext (ContinuousLinearMap.ext fun v => hi (DFunLike.congr_fun
      (show D*X.val = D*Y.val from congrArg Subtype.val he) v))
  obtain ⟨X,hx⟩ := LinearMap.injective_iff_surjective.mp hf
    ⟨(b:ℂ) • (1 : BOp ι),(Supported.one S).smul _⟩
  have he (v) : D (X.val v) = (b:ℂ) • v :=
    DFunLike.congr_fun (show D*X.val = (b:ℂ) • (1 : BOp ι) from congrArg Subtype.val hx) v
  refine ⟨X.val,X.property,ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_,fun v => hi ?_⟩
  · intro v
    have hv := h (X.val v)
    rw [he,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb] at hv
    rw [one_mul]
    exact le_of_mul_le_mul_left hv hb
  · rw [he,map_smul]
end

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : Finset ι} {A B H : BOp ι}
    {V : Submodule ℂ (State ι)} {v w : State ι} {a b c ε η δ : ℝ}
def Weak (V : Submodule ℂ (State ι)) (S : Finset ι) : Prop :=
  ∀ A : BOp ι, Supported S 0 A → ‖A‖ ≤ 1 → ∀ v ∈ V, ‖v‖ = 1 → ∀ w ∈ V, ‖w‖ = 1 →
    Cooling.val A v - Cooling.val A w ≤ 1/4
end

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : Finset ι} {A B H : BOp ι}
    {V : Submodule ℂ (State ι)} {v w : State ι} {a b c ε η δ : ℝ}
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
end

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : Finset ι} {A B H : BOp ι}
    {V : Submodule ℂ (State ι)} {v w : State ι} {a b c ε η δ : ℝ}
theorem Weak.approximate (h : Weak V S) (hd : 0 < finrank ℂ V) (ha : star A = A)
    (hp : 0 < ε) (hl : ‖leak V A‖ ≤ ε) (he : error (Supported.space S 0) A ≤ ε) :
    ∃ a : ℝ, ‖block V A a‖ ≤ 37*ε := by
  obtain ⟨B,hb,hs,hc⟩ := self_approximation ha he
  have hB : ‖leak V B‖ ≤ 2*ε := by
    have hh := norm_sub_norm_le (leak V B) (leak V A)
    rw [norm_sub_rev,show leak V A - leak V B = leak V (A-B) by
      rw [Resolution.leak,Resolution.leak,Resolution.leak,mul_sub,sub_mul]] at hh
    linarith only [hl,hh,leak_norm V (A-B),hc]
  obtain ⟨a,ha⟩ := h.scalar hd hb hs (by positivity) hB
  exact ⟨a,by linarith only [block_change V A B a,ha,hc]⟩

theorem Weak.amplify (h : Weak V S) (hd : 0 < finrank ℂ V) (hg : Gap V H c η δ)
    (ha : star A = A) (hn : ‖A‖ ≤ 1) (n : ℕ)
    (he : error (Supported.space S 0) (smoothen H δ A n) ≤ 1/4^n) :
    ∃ a : ℝ, ‖block V A a‖ ≤ 37/2^n := by
  have hl : ‖leak V (smoothen H δ A n)‖ ≤ 1/4^n :=
    (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact (hg.suppressed A n).trans hn)
  obtain ⟨a,hb⟩ := h.approximate hd (smoothen_self hg.self ha δ n) (by positivity) hl he
  refine ⟨a,(hg.recover A a n).trans ((mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_)⟩
  rw [show (4:ℝ) = 2*2 by norm_num,mul_pow]
  field_simp
end

end FCI.Bose.Spin
