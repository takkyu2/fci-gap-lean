module

public import FCI.FockInclusion
public import FCI.PulseSquare

/-!
# Replacing a patch of a fermionic state and keeping all exterior neutral observables
-/

@[expose] public section
noncomputable section
open Finset
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Fock

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

namespace Fibres
open Box Cooling
variable {f : ι ↪ κ} (p : Fibres f) {A : BOp ι} {T : Finset ι} {d : ℤ}

def column (v : State ι) (s : Finset ι) := (observe s).smulRight v

theorem column_apply (v : State ι) (s : Finset ι) (w : State ι) :
    column v s w = w s • v := rfl

theorem column_sum (v : State ι) (s : Finset ι) :
    column v s = ∑ t, v t • boundedOp (matrixUnit t s) := by
  apply ContinuousLinearMap.ext
  intro w
  rw [column_apply]
  conv_lhs => rw [← atom_sum v,smul_sum]
  rw [sum_apply]
  refine sum_congr rfl fun t _ => ?_
  rw [smul_apply,smul_comm]
  congr 1
  apply PiLp.ext
  intro u
  simp [atom,boundedOp,unit_at]

def replace (v : State ι) (w : State κ) (s : Finset ι) :=
  p.includeOp (column v s) w

theorem read_replace (v : State ι) (w : State κ) (s : Finset ι) (j : p.J) :
    p.read j (p.replace v w s) = (p.read j w s) • v := by
  rw [replace,read_include,column_apply]

theorem replace_inner (v v' : State ι) (w w' : State κ) :
    ∑ s, ⟪p.replace v w s,p.replace v' w' s⟫_ℂ = ⟪w,w'⟫_ℂ * ⟪v,v'⟫_ℂ := by
  calc
    _ = ∑ s, ∑ j, ⟪p.read j (p.replace v w s),p.read j (p.replace v' w' s)⟫_ℂ :=
      sum_congr rfl fun s _ => (p.inner ..).symm
    _ = _ := by
      rw [sum_comm,← p.inner w w',sum_mul]
      refine sum_congr rfl fun j _ => ?_
      rw [PiLp.inner_apply,sum_mul]
      refine sum_congr rfl fun s _ => ?_
      rw [read_replace,read_replace,inner_smul_left,inner_smul_right,RCLike.inner_apply]
      ring

theorem replace_norm (v : State ι) (w : State κ) :
    ∑ s, ‖p.replace v w s‖^2 = ‖w‖^2*‖v‖^2 := by
  have he := p.replace_inner v v w w
  have h {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (u : E) :
      ⟪u,u⟫_ℂ = ((‖u‖^2:ℝ):ℂ) := by rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]; rfl
  simp only [h,← Complex.ofReal_sum,← Complex.ofReal_mul] at he
  exact Complex.ofReal_injective he

theorem replace_in (X : BOp ι) (v : State ι) (w : State κ) (s : Finset ι) :
    p.includeOp X (p.replace v w s) = p.replace (X v) w s := by
  apply p.ext
  intro j
  rw [read_include,read_replace,map_smul,read_replace]

theorem replace_out {S : Finset κ} {Y : BOp κ} (h : Supported S 0 Y)
    (he : Disjoint S (univ.map f)) (v : State ι) (w : State κ) (s : Finset ι) :
    Y (p.replace v w s) = p.replace v (Y w) s := by
  unfold replace
  rw [column_sum,map_sum,sum_apply,sum_apply,map_sum]
  refine sum_congr rfl fun t _ => ?_
  have ht : Supported univ ((s.card:ℤ)-t.card) (boundedOp (matrixUnit t s)) := Body.unit _ _
  rw [map_smul,smul_apply,map_smul,smul_apply,
    ← mul_apply_eq_comp,(h.commute (p.support ht) he).eq,
    mul_apply_eq_comp]

theorem inside_value (X : BOp ι) (v : State ι) {w : State κ} (hw : ‖w‖ = 1) :
    ∑ s, Cooling.val (p.includeOp X) (p.replace v w s) = Cooling.val X v := by
  simp only [Cooling.val,replace_in,← Complex.re_sum,replace_inner,
    inner_self_eq_norm_sq_to_K,hw,RCLike.ofReal_one,one_pow,one_mul]

theorem outside_value {S : Finset κ} {Y : BOp κ} (h : Supported S 0 Y)
    (he : Disjoint S (univ.map f)) {v : State ι} (hv : ‖v‖ = 1) (w : State κ) :
    ∑ s, Cooling.val Y (p.replace v w s) = Cooling.val Y w := by
  simp only [Cooling.val,replace_out p h he,← Complex.re_sum,replace_inner,
    inner_self_eq_norm_sq_to_K,hv,RCLike.ofReal_one,one_pow,mul_one]

end Fibres

end FCI.Fock
