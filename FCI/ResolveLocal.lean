module

public import FCI.ResolveSpread
public import FCI.QuotientAverage

/-!
# Local approximation and recovery of the original compressed observable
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


open Radius

theorem self_approximation (ha : star A = A)
    (h : error (Supported.space S 0) A ≤ ε) :
    ∃ B : BOp ι, Supported S 0 B ∧ star B = B ∧ ‖A-B‖ ≤ ε := by
  obtain ⟨Y,hy,he⟩ := nearest (Supported.space S 0) A
  have hl : Supported S 0 Y := hy
  let f := fun X : BOp ι => (2:ℂ)⁻¹ • (X + star X)
  refine ⟨f Y,(hl.add (by simpa only [neg_zero] using hl.adj)).smul _,?_,?_⟩
  · rw [show f Y = _ • _ from rfl,star_smul,star_add,star_star,star_inv₀,star_ofNat,add_comm]
  have heq : A-f Y = f (A-Y) := by
    have h₁ : f A = A := by unfold f; rw [ha,← two_smul ℂ,inv_smul_smul₀ (by norm_num)]
    calc
      _ = f A - f Y := by rw [h₁]
      _ = _ := by unfold f; rw [star_sub,← smul_sub]; congr 1; abel
  rw [heq,show f (A-Y) = _ • _ from rfl,norm_smul,norm_inv,Complex.norm_ofNat]
  have hh := norm_add_le (A-Y) (star (A-Y))
  rw [norm_adj] at hh
  linarith only [hh,he,h]

theorem block_change (V : Submodule ℂ (State ι)) (A B : BOp ι) (a : ℝ) :
    ‖block V A a‖ ≤ ‖block V B a‖ + ‖A-B‖ := by
  have he := norm_sub_norm_le (block V A a) (block V B a)
  rw [show block V A a - block V B a =
    V.starProjection*(A-B)*V.starProjection by
      rw [block,block,sub_sub_sub_cancel_right,mul_sub,sub_mul]] at he
  linarith only [he,projection_sandwich V (A-B)]

theorem Weak.approximate (h : Weak V S) (hd : 0 < finrank ℂ V) (ha : star A = A)
    (hp : 0 < ε) (hl : ‖leak V A‖ ≤ ε) (he : error (Supported.space S 0) A ≤ ε) :
    ∃ a : ℝ, ‖block V A a‖ ≤ 37*ε := by
  obtain ⟨B,hb,hs,hc⟩ := self_approximation ha he
  have hB : ‖leak V B‖ ≤ 2*ε := by
    have hh := norm_sub_norm_le (leak V B) (leak V A)
    rw [norm_sub_rev,show leak V A - leak V B = leak V (A-B) by
      rw [leak,leak,leak,mul_sub,sub_mul]] at hh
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

end Resolution
end FCI.Flow
