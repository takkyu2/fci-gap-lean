module

public import FCI.Bose.Cap.Edge

/-!
# Local bound on the component outside the occupation box
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Cap
open Canonical Hol
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K n : ℕ}
    {i j : ι} {v w : Ket ι K} {f : ι → ℂ}
variable {p q : Word ι} {s : Config ι K} {c : ℕ} {a : ℝ}
variable {X Y : Word ι → ℂ} {far : Bool}

def loss (a : ℝ) (i : ι) (v : Ket ι K) := √(tax a*ledger a i v)

theorem shifted_CS (a : ℝ) (i : ι) (p q : Word ι) (v w : Ket ι K) :
    ∑ s, ‖w (s+jump K p)‖*√(tax a*slot a i v (s+jump K q)) ≤ ‖w‖*loss a i v := by
  have hh (s) := mul_nonneg (tax_nn a) (slot_nn a i v s)
  have hk : (∑ s, ‖w (s+jump K p)‖^2) = ‖w‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Fintype.sum_equiv (Equiv.addRight (jump K p)) _ _ (fun _ => rfl)
  unfold loss
  apply le_of_sq_le_sq _ (by positivity)
  refine (sum_mul_sq_le_sq_mul_sq univ (fun s => ‖w (s+jump K p)‖)
    (fun s => √(tax a*slot a i v (s+jump K q)))).trans_eq ?_
  simp only [hk,mul_pow,Real.sq_sqrt (hh _),Real.sq_sqrt (mul_nonneg (tax_nn a) (ledger_nn a i v)),
    ← mul_sum,slot_sum]

theorem edge_word (h : Cut a c) (hv : Limited c v) (hw : Outside c i w) (p q : Word ι) :
    ‖⟪lowerWord K p w,lowerWord K q v⟫_ℂ‖ ≤ touches i p * (‖w‖*loss a i v) := by
  rw [PiLp.inner_apply]
  refine (norm_sum_le ..).trans ((sum_le_sum fun s _ => edge_scalar h hv hw s p q).trans ?_)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (shifted_CS ..) (touches_nn ..)

theorem edge_detect (h : Cut a c) (hv : Limited c v) (hw : Outside c i w) (X : Word ι → ℂ) :
    ‖⟪detect K X w,detect K X v⟫_ℂ‖ ≤ size X*loadAt X i*(‖w‖*loss a i v) := by
  rw [detect_form,form,size,loadAt,mul_sum,sum_mul]
  refine (norm_sum_le ..).trans (sum_le_sum fun p _ => ?_)
  rw [sum_mul,sum_mul]
  refine (norm_sum_le ..).trans (sum_le_sum fun q _ => ?_)
  rw [norm_mul,norm_mul,Complex.norm_conj]
  refine (mul_le_mul_of_nonneg_left (edge_word h hv hw p q) (by positivity : 0 ≤ ‖X p‖ * ‖X q‖)).trans_eq ?_
  ring

end FCI.Bose.Cap
