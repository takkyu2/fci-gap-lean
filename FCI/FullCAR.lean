module

public import FCI.MatrixUnit
public import FCI.Canonical

/-!
# Every charge-preserving physical operator is neutral on the full torus
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.Fock
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def atom (s : Finset ι) : State ι := WithLp.toLp 2 fun t => if t = s then 1 else 0

theorem atom_sector (s : Finset ι) : Sector s.card (atom s) := by
  intro t ht
  have he : t = s := by simpa [atom] using ht
  exact congrArg card he

theorem atom_sum (v : State ι) : ∑ t, v t • atom t = v := by
  apply PiLp.ext
  intro s
  rw [← observe_at,map_sum]
  simp [atom]

theorem matrix_expansion (A : Op ι) :
    A = ∑ t, ∑ s, A (atom t) s • matrixUnit s t := by
  apply LinearMap.ext
  intro v
  conv_lhs => rw [← atom_sum v,map_sum]
  rw [LinearMap.sum_apply]
  refine sum_congr rfl fun t _ => ?_
  rw [map_smul,LinearMap.sum_apply]
  apply PiLp.ext
  intro u
  rw [eq_comm,← observe_at,map_sum]
  simp only [observe_at,LinearMap.smul_apply,PiLp.smul_apply,smul_eq_mul,unit_at,
    mul_ite,mul_zero]
  simp [mul_comm]

theorem Conserves.body {A : Op ι} (h : Conserves A) : Body univ 0 A := by
  rw [matrix_expansion A]
  refine .sum fun t _ => .sum fun s _ => ?_
  by_cases he : A (atom t) s = 0
  · rw [he,zero_smul]
    exact .zero _
  have hh := (mem_sector.mp (h.sector _ _ (mem_sector.mpr (atom_sector t)))) s he
  have hu := Body.unit s t
  rw [hh,sub_self] at hu
  exact .smul _ hu

theorem Conserves.supported {A : BOp ι} (h : Conserves A.toLinearMap) :
    Supported univ 0 A := h.body

end FCI.Fock
