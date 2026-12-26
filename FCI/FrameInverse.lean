module

public import FCI.Neumann

/-!
# Inverting the physical symbol with an exponential weight
-/

@[expose] public section
noncomputable section
open Real Topology Filter
namespace FCI.Harmonic
open Box _root_.FCI.Frame

def difference (z : Site) : ℂ := (if z = 0 then 1 else 0) - (coefficient z:ℂ)
def defect (t : Twist) : ℂ := 1 - (F t.1 t.2:ℂ)

theorem scalar_atom (z : Site) :
    ((1-p₁:ℝ):ℂ) * atom 0 0 z + (p₁:ℂ) * atom 1 1 z = (coefficient z:ℂ) := by
  have hj : jet 1 1 (Z z) = ↑(1-g*m z:ℝ) := by
    simp [jet,orb,_root_.FCI.Frame.slope,Complex.conj_mul',← Complex.ofReal_pow,Z_norm,sub_eq_add_neg,add_comm]
  have hp : (p₁:ℂ)*g = 1 := by exact_mod_cast pg
  rw [atom,atom,hj,show jet 0 0 (Z z) = 1 by simp [jet,orb],coefficient]
  push_cast
  linear_combination -(parity z:ℂ) * (q:ℂ)^m z * (m z:ℂ) * hp

theorem difference_norm (z : Site) : ‖difference z‖ = off z := by
  by_cases hz : z = 0
  · subst z
    norm_num [difference,coefficient,m,parity,off,show (0:Site) = (0,0) by rfl]
    rfl
  · have hh : z ≠ (0,0) := hz
    simp [difference,hz,off,hh]

theorem scalar_series (t : Twist) :
    HasSum (fun z => character z t * coefficient z) (F t.1 t.2:ℂ) := by
  have he := ((atom_series 0 0 t).mul_left ((1-p₁:ℝ):ℂ)).add
    ((atom_series 1 1 t).mul_left (p₁:ℂ))
  rw [← weighted_eq,weighted]
  have hh (z : Site) : character z t * (coefficient z:ℂ) =
      ((1-p₁:ℝ):ℂ) * (character z t * atom 0 0 z) +
      (p₁:ℂ) * (character z t * atom 1 1 z) := by rw [← scalar_atom]; ring
  rw [funext hh]
  exact he

theorem defect_series (t : Twist) :
    HasSum (fun z => character z t * difference z) (defect t) := by
  have he (z : Site) : character z t * difference z =
      (if z = 0 then 1 else 0) - character z t * (coefficient z:ℂ) := by
    by_cases hz : z = 0 <;> simp [difference,hz,character_zero,mul_sub]
  rw [funext he]
  exact (hasSum_ite_eq 0 1).sub (scalar_series t)

theorem scalar_bound (z : Site) :
    |coefficient z| ≤ q^m z * (1+‖Z z‖)^2 := by
  rw [abs_coefficient,mul_comm]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg q_pos.le _)
  have hu : (m z:ℝ) ≤ ‖Z z‖^2 := by
    rw [Z_norm]
    nlinarith [g_bounds.1,Nat.cast_nonneg (α := ℝ) (m z)]
  rw [abs_le]
  constructor <;> nlinarith [norm_nonneg (Z z),Nat.cast_nonneg (α := ℝ) (m z)]

theorem defect_expands {r : ℝ} (hr : r ≤ 1/8) : Expands r defect difference := by
  refine ⟨(rho_sum.mul_left 8).of_nonneg_of_le (cost_nn _ _) ?_,defect_series⟩
  intro z
  rw [cost,difference_norm]
  have he := (le_abs_self (off z)).trans ((off_le z).trans (scalar_bound z))
  exact (mul_le_mul_of_nonneg_left he (weight_pos _ _).le).trans (gauss_weight hr z)

theorem mass_cont {a : Site → ℂ} {b : ℝ} (hb : 0 < b) (hs : Summable (cost b a)) :
    ContinuousAt (fun r => mass r a) 0 := by
  apply ContinuousOn.continuousAt _ (Iic_mem_nhds hb)
  refine continuousOn_tsum (f := fun z r => cost r a z) ?_ hs ?_
  · intro z
    unfold cost weight
    fun_prop
  · intro z r hr
    rw [Real.norm_eq_abs,abs_of_nonneg (cost_nn _ _ _)]
    exact cost_mono hr a z

theorem defect_budget :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1/8 ∧ Budget r (66/1000) defect := by
  have h0 : mass 0 difference = d := by simp [mass,cost,difference_norm,weight,d]
  have hc := mass_cont (by norm_num : (0:ℝ) < 1/8) (defect_expands le_rfl).finite
  have hh : ∀ᶠ r in 𝓝[>] (0:ℝ), mass r difference < 66/1000 :=
    (hc.tendsto.eventually_lt_const (h0.trans_lt price)).filter_mono nhdsWithin_le_nhds
  obtain ⟨r,hr,hb⟩ := (hh.and (show ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Set.Ioc 0 (1/8) from
    Ioc_mem_nhdsGT (by norm_num))).exists
  exact ⟨r,hb.1,hb.2,_,defect_expands hb.2,hr.le⟩

theorem inverse_budget :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1/8 ∧
    Budget r (1000/934) (fun t => (F t.1 t.2:ℂ)⁻¹) ∧
    Budget r (99/934) (fun t => 1-(frameFloor:ℂ)*(F t.1 t.2:ℂ)⁻¹) := by
  obtain ⟨r,hr,hu,h⟩ := defect_budget
  refine ⟨r,hr,hu,?_,?_⟩
  · have hi := h.neumann hr.le (by norm_num)
    norm_num [defect] at hi ⊢
    exact hi
  · have hi := h.attenuation hr.le (by norm_num) (c := frameFloor) (by norm_num [frameFloor])
    norm_num [defect,frameFloor] at hi ⊢
    exact hi

end FCI.Harmonic
