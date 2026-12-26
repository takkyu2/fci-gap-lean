module

public import FCI.Bose.Canonical.Minimum

/-!
# Local occupation bounds from a common maximum of the contact density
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
variable {w : Full L H K} {p : ℂ → ℝ} {s a b : ℝ} {N : ℕ}
open Matrix
variable {hp : Mild p}

theorem scalar_norm (p : SiteId L H) :
    ‖scalar (loc p.1) p.2‖ = 2 * exp (‖Bose.tile p‖^2/4) := by
  have he (i : Site) : ‖(parity i : ℂ)‖ = 1 := by rw [parity_pow,norm_zpow]; simp
  rw [scalar,norm_div,norm_mul,he,one_mul,Complex.norm_exp,weightAt,norm_div,gaussian_norm,
    Complex.norm_ofNat,norm_zero,zero_sub,norm_neg,div_div_eq_mul_div,div_eq_mul_inv,← exp_neg]
  rw [mul_comm _ 2,mul_assoc,← exp_add]
  congr 2
  simp only [Bose.tile,Complex.div_ofNat_re,Complex.add_re,Complex.ofReal_re,Complex.mul_re,
    Complex.conj_re,Complex.conj_im,Complex.sq_norm,Complex.normSq_apply,Complex.add_im]
  ring

theorem factor_norm (p : SiteId L H) : ‖sampleFactor p‖ = 2 * contactScale := by
  have hc : 0 ≤ contactScale := by unfold contactScale; positivity
  rw [sampleFactor,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (env_pos _),
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc,scalar_norm,envelopeAt,norm_small,
    show -(‖Bose.tile p‖^2/2)/2 = -(‖Bose.tile p‖^2/4) by ring,exp_neg]
  field_simp

theorem factor_lower (p : SiteId L H) : 1 ≤ ‖sampleFactor p‖^2 := by
  rw [factor_norm,mul_pow,contactScale,sq_sqrt (by norm_num)]
  norm_num

structure Ceiling (t : Twist) (v : Full L H K) (D : ℝ) : Prop where
  nn : 0 ≤ D
  bound : ∀ x, mass t v x ≤ D

variable {D : ℝ}

theorem Ceiling.one (hd : Ceiling θ v D) (hs : Sampled L H θ) (hv : Below n v) (hk : n < K)
    (hq : Vacant θ v) (i : SiteId L H) :
    ‖down K i v‖^2 ≤ 2 * (‖v‖^2+D) := by
  have he := row_occupation hs hk hv (Bose.tile i)
  rw [hq.sample,norm_smul,mul_pow] at he
  linarith only [he,hd.bound (Bose.tile i),sq_nonneg ‖v‖,
    mul_le_mul_of_nonneg_right (factor_lower i) (sq_nonneg ‖down K i v‖)]

theorem Ceiling.two (hd : Ceiling θ v D) (hs : Sampled L H θ) (hv : Below n v) (hk : n < K)
    (hq : Vacant θ v) (x : ℂ) (i : SiteId L H) :
    ‖row L H K θ x (down K i v)‖^2 ≤ 7 * (‖v‖^2+D) := by
  have he := row_pair_bound hs hk hv x (Bose.tile i)
  rw [hq.sample,map_smul,norm_smul,mul_pow] at he
  linarith only [he,hd.bound x,hd.bound (Bose.tile i),hd.nn,sq_nonneg ‖v‖,
    mul_le_mul_of_nonneg_right (factor_lower i) (sq_nonneg ‖row L H K θ x (down K i v)‖)]

end FCI.Bose.Canonical
