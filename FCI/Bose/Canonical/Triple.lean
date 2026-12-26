module

public import FCI.Bose.Canonical.Exchange

/-!
# A uniform-in-displacement majorant and the three-body relative mass
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical
open Box MeasureTheory Hol
open _root_.FCI.Frame
variable {L H K n m : ℕ} {θ : Twist} {x y z u : ℂ}
variable {v : Full L H K}
open JetSeries Radial

variable (t : Twist) (v : Full L H K)

def triDensity (x u : ℂ) := ‖row L H K t (x+large u) (removed t v x)‖^2

theorem triDensity_cont : Continuous (Function.uncurry (triDensity t v)) := by
  change Continuous (fun p : ℂ × ℂ => ‖row L H K t (p.1+large p.2) (removed t v p.1)‖^2)
  simp only [row,mode,LinearMap.sum_apply,LinearMap.smul_apply]
  fun_prop

theorem tri_norm (u x : ℂ) :
    ‖tri t v 0 u (small x)‖^2 = exp (‖u‖^2) * triDensity t v x u := by
  rw [tri,triDensity,bare_tri,pairFactor,small_add,small_large,add_zero,norm_smul,
    norm_mul,norm_pow,mul_pow _ _ 2,mul_pow _ _ 2,amplitude_sq,amplitude_sq,norm_smul,norm_mul,
    norm_pow,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (env_pos _),abs_of_pos (env_pos _),norm_zero,zero_pow (by decide),exp_zero,add_zero]
  ring

variable [NeZero L] [NeZero H]

theorem density_three (u : ℂ) :
    ∫ x in dom L H, triDensity t v x u = bell (2/3) u * ‖fThree t v (-u)‖^2 := by
  have he := triVec_inner t v 0 u 0 u
  have eq (a : Cloud L H K) : ⟪a,a⟫_ℂ = ((‖a‖^2:ℝ):ℂ) := by
    rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]; rfl
  rw [eq,eq,map_zero,mul_zero,zero_add,
    zero_add,zero_sub,Complex.conj_mul',triVec] at he
  simp only [← Complex.ofReal_pow,pack_norm L H (tri_cont ..),tri_norm,integral_const_mul] at he
  have ha : exp (‖u‖^2) * (∫ x in dom L H, triDensity t v x u) =
      exp (‖u‖^2/3) * ‖fThree t v (-u)‖^2 := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_div,Complex.ofReal_ofNat,
      Complex.ofReal_pow] using he
  apply mul_left_cancel₀ (exp_pos (‖u‖^2)).ne'
  rw [ha,← mul_assoc,bell,← exp_add]
  ring_nf

theorem growth_three : ∃ C, Hol.Growth (fThree t v) C := by
  obtain ⟨M,hM,hm⟩ := row_bound t L H K
  refine ⟨M^2 * ∫ x in dom L H, mass t v x, mul_nonneg (sq_nonneg _)
    (integral_nonneg (fun _ => sq_nonneg _)),fun u => ?_⟩
  have h := density_three t v (-u)
  rw [neg_neg,bell,norm_neg,neg_mul,exp_neg,← div_eq_inv_mul] at h
  rw [mul_comm (exp _),← div_le_iff₀ (exp_pos _),← h,← integral_const_mul]
  apply integral_mono
    (((triDensity_cont t v).comp (continuous_id.prodMk (continuous_const (y := -u)))).continuousOn.integrableOn_compact
      (compact_dom ..)) ((mass_int t v).const_mul _)
  intro x
  simpa only [Function.comp_apply,Function.uncurry_apply_pair,id_eq,triDensity,mass,mul_pow] using
    pow_le_pow_left₀ (norm_nonneg _) (hm (x+large (-u)) (removed t v x)) 2

def threeMass (n : ℕ) := weight * Hol.mass (2/3) (fThree t v) n

omit [NeZero L] [NeZero H] in
theorem threeMass_nn (n : ℕ) : 0 ≤ threeMass t v n :=
  mul_nonneg weight_pos.le (Hol.mass_nn (by norm_num) _ _)

end FCI.Bose.Canonical
