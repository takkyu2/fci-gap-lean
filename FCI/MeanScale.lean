module

public import FCI.MeanRegion
public import FCI.ExpScale

/-!
# Linearly many averaging steps inside a fixed fraction of the short side
-/

@[expose] public section
noncomputable section
open Real Finset Module MeasureTheory Filter Topology
namespace FCI.Radius
open Cooling Box Screen Fock Flow Flow.Resolution

variable {L H : ℕ} [NeZero L] [NeZero H] {r V M N R D δ ν κ a b m ρ : ℝ}
    {x y : Cell L H} {A B K : EndC L H} {T : Submodule ℂ (Space L H)}


theorem mean_scale (hr : 0 < r) (hd : 0 < δ) (hm : 0 ≤ M) (hρ : 0 < ρ) (V : ℝ) :
    ∃ a > 0, ∀ᶠ m : ℝ in atTop, ∃ n : ℕ,
      exp (4*r*(ρ/16*m))*V*exp ((speed V M+1)*(n*duration δ) - (r/2)*(ρ*m)) ≤ 1/4^n ∧
      37/2^n ≤ exp (-a*m) := by
  let D := log 4+(speed V M+1)*duration δ
  have hv := velocity_pos V hm
  have ht := duration_pos hd
  have hl := log_pos (show (1:ℝ) < 4 by norm_num)
  have hl' := log_pos (show (1:ℝ) < 2 by norm_num)
  have hD : 0 < D := by unfold D; positivity
  let k := (r*ρ/8)/D
  have hk : 0 < k := by unfold k; positivity
  have hkd : k*D = r*ρ/8 := div_mul_cancel₀ _ hD.ne'
  let a := log 2*k/4
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a,ha,?_⟩
  filter_upwards [eventually_ge_atTop (2/k),Mesh.poly_exp V 0 (by positivity : 0 < r*ρ/8),
    Mesh.poly_exp 37 0 ha] with m h₀ h₁ h₂
  let n := ⌊k*m⌋₊
  have hs : 2 ≤ k*m := by rw [mul_comm]; exact (div_le_iff₀ hk).mp h₀
  have hn : (n:ℝ) ≤ k*m := Nat.floor_le (by linarith)
  have hn' : k*m/2 ≤ (n:ℝ) := by linarith only [hs,Nat.lt_floor_add_one (k*m)]
  rw [pow_zero,mul_one] at h₁ h₂
  refine ⟨n,?_,?_⟩
  · have hx : (4:ℝ)^n = exp ((n:ℝ)*log 4) := by rw [exp_nat_mul,exp_log (by norm_num)]
    rw [le_div_iff₀ (by positivity),hx]
    have hb := mul_le_mul_of_nonneg_right hn hD.le
    rw [mul_right_comm k m D,hkd] at hb
    unfold D at hb
    have he : 4*r*(ρ/16*m)+r*ρ/8*m+((speed V M+1)*(n*duration δ)-(r/2)*(ρ*m))+
        n*log 4 ≤ 0 := by linarith only [hb]
    exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h₁ (exp_pos _).le) (exp_pos _).le) (exp_pos _).le)
      (by rw [← exp_add,← exp_add,← exp_add]; exact exp_le_one_iff.mpr he)
  · rw [div_le_iff₀ (by positivity),show (2:ℝ)^n = exp ((n:ℝ)*log 2) by
      rw [exp_nat_mul,exp_log (by norm_num)],← exp_add]
    refine h₂.trans (exp_le_exp.mpr ?_)
    unfold a
    linarith only [mul_le_mul_of_nonneg_right hn' hl'.le]

end FCI.Radius
