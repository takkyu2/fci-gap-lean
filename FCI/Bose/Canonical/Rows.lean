module

public import FCI.Bose.Canonical.Grade

/-!
# Canonical rows and the exact commutator below the occupancy ceiling
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {K n : ℕ}
variable {v w : Ket ι K} {i j : ι} {s : Config ι K}

def mode (K : ℕ) (f : ι → ℂ) := ∑ i, f i • down K i

theorem mode_apply (f : ι → ℂ) (v : Ket ι K) : mode K f v = ∑ i, f i • down K i v := by
  simp only [mode,LinearMap.sum_apply,LinearMap.smul_apply]

theorem adj_apply (f : ι → ℂ) (v : Ket ι K) :
    LinearMap.adjoint (mode K f) v = ∑ i, conj (f i) • up K i v := by
  simp only [mode,map_sum,map_smulₛₗ,adjoint_down,LinearMap.sum_apply,LinearMap.smul_apply]

theorem Below.ann (hv : Below (n+1) v) (f : ι → ℂ) : Below n (mode K f v) := by
  rw [mode_apply]
  exact (slab ..).sum_mem (fun i _ => (slab ..).smul_mem _ (hv.down i))

theorem Below.mode (hv : Below n v) (f : ι → ℂ) : Below n (Canonical.mode K f v) :=
  (hv.mono (Nat.le_succ n)).ann f

theorem Below.adj (hv : Below n v) (f : ι → ℂ) :
    Below (n+1) (LinearMap.adjoint (Canonical.mode K f) v) := by
  rw [adj_apply]
  exact (slab ..).sum_mem (fun i _ => (slab ..).smul_mem _ (hv.up i))

theorem mode_mode (f g : ι → ℂ) (v : Ket ι K) :
    mode K f (mode K g v) = mode K g (mode K f v) := by
  simp only [mode_apply,map_sum,map_smul,smul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    rw [down_down v j i,smul_comm]

theorem mode_adjoint (f g : ι → ℂ) (hv : Free v) :
    mode K f (LinearMap.adjoint (mode K g) v) =
      LinearMap.adjoint (mode K g) (mode K f v) + (∑ i, f i * conj (g i)) • v := by
  simp only [mode_apply,adj_apply,map_sum,map_smul,smul_sum]
  conv_rhs => lhs; rw [sum_comm]
  simp only [commutator hv,smul_add,sum_add_distrib,smul_ite,smul_zero,
    sum_ite_eq',mem_univ,ite_true,Finset.sum_smul,smul_smul]
  congr 1
  · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [mul_comm]
  · exact sum_congr rfl fun i _ => by rw [mul_comm]

theorem mode_norm (f : ι → ℂ) (hv : Free v) :
    ‖LinearMap.adjoint (mode K f) v‖^2 =
      ‖mode K f v‖^2 + (∑ i, ‖f i‖^2) * ‖v‖^2 := by
  have h : (∑ i, f i * conj (f i)) = ((∑ i, ‖f i‖^2:ℝ):ℂ) := by
    simp only [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_sum]
  have hs (w : Ket ι K) : ‖w‖^2 = (⟪w,w⟫_ℂ).re :=
    InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _
  rw [hs,LinearMap.adjoint_inner_right,
    mode_adjoint f f hv,h,inner_add_left,LinearMap.adjoint_inner_left,inner_smul_left,
    Complex.conj_ofReal,Complex.add_re,Complex.re_ofReal_mul]
  rw [← hs,← hs]

end FCI.Bose.Canonical
