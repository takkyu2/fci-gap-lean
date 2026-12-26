module

public import FCI.UniformLocal

/-!
# A finite mesh obstruction to a distinguished complex line

The projective phase is fixed algebraically. Norms on the rank-three
fibres need not be preserved by transport, even along a closed path.
-/

@[expose] public section
noncomputable section
open Real Finset
namespace FCI.Box.Mesh

theorem cube_norm : ‖cubeRoot‖ = 1 := by
  rw [cubeRoot,show 2*(π:ℂ)*Complex.I/3 = ↑(2*π/3 : ℝ)*Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem cube_separated : 1 ≤ ‖1-cubeRoot‖ := by
  have hp : cubeRoot^3 = 1 := by
    rw [cubeRoot,← Complex.exp_nat_mul,show (↑(3:ℕ):ℂ)*(2*π*Complex.I/3) =
      2*π*Complex.I by push_cast; ring,Complex.exp_two_pi_mul_I]
  have hn : 1-cubeRoot ≠ 0 := by
    intro he
    have hh : cubeRoot^1 = 1 := by rw [pow_one,(sub_eq_zero.mp he).symm]
    have := cube_order hh
    omega
  have h : 1+cubeRoot+cubeRoot^2 = 0 := by
    apply mul_left_cancel₀ hn
    linear_combination -hp
  have hh : (3:ℂ) = (1-cubeRoot)*(2+cubeRoot) := by linear_combination h
  have h₁ := norm_add_le (2:ℂ) cubeRoot
  rw [cube_norm] at h₁
  have h₂ := mul_le_mul_of_nonneg_left h₁ (norm_nonneg (1-cubeRoot))
  rw [← norm_mul,← hh] at h₂
  norm_num at h₂
  linarith

def phase (z : ℂ) := z / (‖z‖:ℂ)

theorem phase_norm {z : ℂ} (hz : 0 < ‖z‖) : ‖phase z‖ = 1 := by
  rw [phase,norm_div,Complex.norm_real,norm_norm,div_self hz.ne']

theorem phase_mul (z w : ℂ) : phase (z*w) = phase z * phase w := by
  rw [phase,phase,phase,norm_mul,Complex.ofReal_mul,div_mul_div_comm]

theorem phase_error {z w : ℂ} (hz : 1/16 ≤ ‖z‖) (hw : 0 < ‖w‖) :
    ‖phase z - phase w‖ ≤ 32 * ‖z-w‖ := by
  have hi : (‖z‖:ℂ)*phase z = z := mul_div_cancel₀ _ (by exact_mod_cast
    (by linarith : (0:ℝ) < ‖z‖).ne')
  have hj : (‖w‖:ℂ)*phase w = w := mul_div_cancel₀ _ (by exact_mod_cast hw.ne')
  have he : (‖z‖:ℂ)*(phase z-phase w) = (z-w) + (↑(‖w‖-‖z‖):ℂ)*phase w := by
    rw [Complex.ofReal_sub,mul_sub,hi,sub_mul,hj]
    abel
  have h := (norm_add_le (z-w) ((↑(‖w‖-‖z‖):ℂ)*phase w))
  rw [← he,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,norm_norm,
    phase_norm hw,mul_one,Real.norm_eq_abs,abs_sub_comm] at h
  linarith only [h,abs_norm_sub_norm_le z w,mul_le_mul_of_nonneg_right hz
    (norm_nonneg (phase z-phase w))]

end FCI.Box.Mesh
