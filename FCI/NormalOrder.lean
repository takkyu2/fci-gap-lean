module

public import FCI.SingleLine

/-!
# Normal ordering and the improved deformation estimate on all sectors
-/

@[expose] public section
noncomputable section
open Finset
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Box
open Fock

variable {L H : ℕ} (t : Deformation)

def realTest (v w : Space L H) (D : Endom L H) :=
  ∑ i, ∑ j, dd t i j * (⟪contracted t i j v,D (down t i (down t j w))⟫_ℂ).re

theorem tested_real (v w : Space L H) (D : Endom L H) :
    2*(tested t v w D).re = realTest t v w D := by
  have he := congrArg Complex.re (tested_expansion t v w D)
  rw [show (2:ℂ) = (↑(2:ℝ):ℂ) by norm_num] at he
  simpa only [realTest,Complex.re_sum,Complex.re_ofReal_mul] using he

def freePair (v : Space L H) := ∑ i, ∑ j, dd t i j ^ 2 * ‖contracted t i j v‖^2
def freeSingle (v : Space L H) := ∑ i, ∑ j, atten t i ^ 2 * singleLine t v i j

variable [NeZero L] [NeZero H]

theorem normal_order (v : Space L H) :
    2*‖mOperator L H t v‖^2 = 2*doublePair t v + 2*freeSingle t v + freePair t v := by
  have hn : (⟪mOperator L H t v,mOperator L H t v⟫_ℂ).re = ‖mOperator L H t v‖^2 :=
    (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  have ha : ⟪v,mOperator L H t (mOperator L H t v)⟫_ℂ =
      tested t v (mOperator L H t v) LinearMap.id := pair_inner t v _
  have hb : ∑ i, ∑ j, atten t j ^ 2 * singleLine t v j i = freeSingle t v := by
    rw [sum_comm,freeSingle]
  rw [← hn,m_symm t,ha,tested_real,doublePair,tested_real]
  simp only [realTest,LinearMap.id_apply,down_scalar,sum_add_distrib,hb,freePair]
  unfold freeSingle
  ring

theorem leg_total (v : Space L H) :
    ∑ i, atten t i ^ 2 * ‖leg t i v‖^2 = freePair t v + freeSingle t v := by
  simp only [leg_square,mul_sum,mul_add,sum_add_distrib,freePair,freeSingle,
    dd,mul_pow,mul_assoc]

theorem normal_positive (v : Space L H) :
    ‖mOperator L H t v‖^2 = doublePair t v + ∑ i, atten t i ^ 2 * ‖leg t i v‖^2 -
      freePair t v / 2 := by
  rw [leg_total]
  linarith only [normal_order t v]

end FCI.Box
