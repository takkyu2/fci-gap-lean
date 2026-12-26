module

public import FCI.Fluctuation

/-!
# A double commutator at the optimizing vector
-/

@[expose] public section
noncomputable section
open Finset
open scoped InnerProductSpace
namespace FCI.Signal
open Cooling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {W : Submodule ℂ E} {v : E} {A B : Obs E}

def twice (X Y : Obs E) := X*(X*Y-Y*X)-(X*Y-Y*X)*X

theorem cross_subspace (hp : ∀ w ∈ W, 0 ≤ Cooling.val A w) (hv : v ∈ W)
    (hz : Cooling.val A v = 0) {w : E} (hw : w ∈ W) :
    (⟪w,A v⟫_ℂ).re + (⟪v,A w⟫_ℂ).re = 0 := by
  have he (u : E) : Cooling.val (pull W.starProjection A) u = Cooling.val A (W.starProjection u) :=
    congrArg Complex.re (pull_inner ..)
  have hh := cross_at_zero (A := pull W.starProjection A) (v := v)
    (fun u => by rw [he]; exact hp _ (W.starProjection_apply_mem u))
    (by rw [he,Submodule.starProjection_eq_self_iff.mpr hv,hz]) w
  rwa [pull_inner,pull_inner,Submodule.starProjection_eq_self_iff.mpr hw,
    Submodule.starProjection_eq_self_iff.mpr hv] at hh

theorem twice_peak (hs : star A = A) (hv : v ∈ W) (hn : ‖v‖ = 1) (hw : A (A v) ∈ W)
    (hh : ∀ w ∈ W, Cooling.val B w ≤ Cooling.val B v * ‖w‖^2) :
    Cooling.val (twice A B) v = 2*(Cooling.val B v * ‖A v‖^2 - Cooling.val B (A v)) := by
  let C := ((Cooling.val B v:ℝ):ℂ) • (1:Obs E) - B
  have hp (w) (h : w ∈ W) : 0 ≤ Cooling.val C w := by
    rw [show C = _ - B from rfl,val_sub,val_smul,val_one]
    exact sub_nonneg.mpr (hh w h)
  have hz : Cooling.val C v = 0 := by simp only [C,val_sub,val_smul,val_one,hn,one_pow,mul_one,sub_self]
  have he := cross_subspace hp hv hz hw
  have hj (u : E) : (⟪A u,A u⟫_ℂ).re = ‖A u‖^2 :=
    (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  simp only [C,sub_apply,smul_apply,one_apply_eq_self,inner_sub_right,inner_smul_right,
    Complex.sub_re,Complex.re_ofReal_mul] at he
  rw [symmetric_of_star hs (A v) v,← symmetric_of_star hs v (A v),hj] at he
  have hk (u w) := symmetric_of_star hs u w
  rw [twice,mul_sub,sub_mul,← mul_assoc]
  simp only [Cooling.val,sub_apply,mul_apply_eq_comp,inner_sub_right,Complex.sub_re]
  rw [← hk v (A (B v)),← hk (A v) (B v),← hk v (B (A v))]
  unfold Cooling.val at he
  linarith only [he]

end FCI.Signal
