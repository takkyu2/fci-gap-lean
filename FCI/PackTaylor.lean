module

public import FCI.Diagonal

/-!
# A continuous field of Taylor coefficients and its integral-space vector
-/

@[expose] public section
noncomputable section
open Metric Finset
open scoped InnerProductSpace
namespace FCI

variable {E : Type*} [NormedAddCommGroup E]

namespace Hol
variable [NormedSpace ℂ E] [CompleteSpace E] {f : ℂ → ℂ → E}

theorem iter_cont (hc : Continuous (Function.uncurry f))
    (hd : ∀ x, Differentiable ℂ (fun s => f s x)) (n : ℕ) (z : ℂ) :
    Continuous (fun x => iteratedDeriv n (fun s => f s x) z) := by
  rw [continuous_iff_continuousAt]
  intro a
  let X := ↥(closedBall a 1)
  let F : C(ℂ × X,E) := ⟨fun p => f p.1 p.2.val,
    hc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩
  have hh := uniform F.curry.continuous (fun x => hd x.val)
  have he : (fun x : X => iteratedDeriv n (fun s => f s x.val) z) =
      ⇑(iteratedDeriv n F.curry z) :=
    funext fun x => iter (ContinuousMap.evalCLM ℂ x) hh n z
  have ht : ContinuousOn (fun x => iteratedDeriv n (fun s => f s x) z) (closedBall a 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun x : X => iteratedDeriv n (fun s => f s x.val) z)
    rw [he]
    exact (iteratedDeriv n F.curry z).continuous
  exact ht.continuousAt (closedBall_mem_nhds _ zero_lt_one)

theorem tay_cont (hc : Continuous (Function.uncurry f))
    (hd : ∀ x, Differentiable ℂ (fun s => f s x)) (n : ℕ) :
    Continuous (fun x => tay (fun s => f s x) n) :=
  continuous_const.smul (iter_cont hc hd n 0)

end Hol

namespace Box
open Hol
variable [InnerProductSpace ℂ E] (L H : ℕ)

theorem pack_fin {ι : Type*} {f : ι → ℂ → E} {s : Finset ι}
    (hc : ∀ i ∈ s, Continuous (f i)) :
    pack L H (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, pack L H (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    rw [pack,dite_eq_left continuous_const]
    exact map_zero (ContinuousMap.toLp 2 (onPatch L H) ℂ)
  | @insert i s hi ih =>
    have h := fun j (hj : j ∈ s) => hc j (mem_insert_of_mem hj)
    simp only [sum_insert hi]
    rw [pack_add L H (hc i (mem_insert_self _ _)) (continuous_finsetSum _ h),ih h]

theorem pack_real {f : ℂ → E} (hc : Continuous f) (a : ℝ) :
    pack L H (fun x => a • f x) = a • pack L H f := by
  simpa only [Complex.coe_smul] using! pack_smul L H hc (a:ℂ)

theorem pack_tay {f : ℂ → ℂ → E} [CompleteSpace E] (hc : Continuous (Function.uncurry f))
    (hd : ∀ x, Differentiable ℂ (fun s => f s x)) (n : ℕ) :
    tay (fun s => pack L H (f s)) n = pack L H (fun x => tay (fun s => f s x) n) := by
  simp only [tay,pack_iter L H hc hd n 0 (iter_cont hc hd n 0),
    pack_smul L H (iter_cont hc hd n 0)]

end Box
end FCI
