module

public import FCI.Bose.Canonical.Fold
public import FCI.Bose.Parent

/-!
# The second quantisation of an orthogonal projection on the truncated Bose space
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {K n : ℕ}
variable {v w : Ket ι K} {i j : ι} {s : Config ι K}
open Matrix Hol
variable {Q : Matrix ι ι ℂ}

def number (K : ℕ) (Q : Matrix ι ι ℂ) : Act ι K :=
  ∑ i, (LinearMap.adjoint (mode K (Q i))).comp (mode K (Q i))

def countQ (Q : Matrix ι ι ℂ) (v : Ket ι K) := ∑ i, ‖mode K (Q i) v‖^2

theorem number_inner (Q : Matrix ι ι ℂ) (v w : Ket ι K) :
    ⟪v,number K Q w⟫_ℂ = ∑ i, ⟪mode K (Q i) v,mode K (Q i) w⟫_ℂ := by
  simp only [number,LinearMap.sum_apply,LinearMap.comp_apply,_root_.inner_sum,LinearMap.adjoint_inner_right]

theorem number_symm (Q : Matrix ι ι ℂ) : (number K Q).IsSymmetric := by
  intro u v
  rw [← inner_conj_symm,number_inner,number_inner,map_sum]
  simp only [inner_conj_symm]

theorem number_ip (Q : Matrix ι ι ℂ) (v : Ket ι K) :
    ip v (number K Q v) = countQ Q v := by
  simp only [ip,number_inner,Complex.re_sum,← show ∀ w : Ket ι K,
    ‖w‖^2 = (⟪w,w⟫_ℂ).re from fun w => (ip_self w).symm,countQ]

theorem countQ_nn (Q : Matrix ι ι ℂ) (v : Ket ι K) : 0 ≤ countQ Q v :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem Below.number (hv : Below (n+1) v) (Q : Matrix ι ι ℂ) :
    Below (n+1) (Canonical.number K Q v) := by
  simp only [Canonical.number,LinearMap.sum_apply,LinearMap.comp_apply]
  exact (slab ..).sum_mem fun i _ => (hv.ann _).adj _

theorem mode_mul (Q : Matrix ι ι ℂ) (f : ι → ℂ) (v : Ket ι K) :
    mode K (f ᵥ* Q) v = ∑ i, f i • mode K (Q i) v := by
  simp only [mode_apply,vecMul,dotProduct,sum_smul,smul_sum,mul_smul]
  rw [sum_comm]

theorem mode_number (hp : Fock.Projector Q) (f : ι → ℂ) (hv : Below n v) (hk : n < K) :
    mode K f (number K Q v) = number K Q (mode K f v) + mode K (f ᵥ* Q) v := by
  have he (i : ι) : (∑ j, f j * conj (Q i j)) = (f ᵥ* Q) i := by
    conv_rhs => rw [← hp.symm]
    simp only [vecMul,dotProduct,conjTranspose_apply,starRingEnd_apply]
  simp only [number,LinearMap.sum_apply,LinearMap.comp_apply,map_sum,
    mode_adjoint _ _ ((hv.mode _).free hk),sum_add_distrib,he]
  congr 1
  · exact sum_congr rfl fun i _ => by rw [mode_mode]
  · rw [← mode_mul,vecMul_vecMul,hp.idem]

theorem number_sq (hp : Fock.Projector Q) (hv : Below n v) (hk : n < K) :
    ‖number K Q v‖^2 = countQ Q v + ∑ i, countQ Q (mode K (Q i) v) := by
  rw [← ip_self,ip,number_symm Q,number_inner,Complex.re_sum,add_comm (countQ Q v)]
  unfold countQ
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hq : Q i ᵥ* Q = Q i := congrFun hp.idem i
  rw [mode_number hp _ hv hk,hq,inner_add_right,Complex.add_re]
  exact congrArg₂ (· + ·) (number_ip Q _) (ip_self _)

end FCI.Bose.Canonical
