module

public import FCI.FormDecay

/-!
# Local form comparison with the terminal functional

The terminal form is left explicit. It vanishes for tests killing the
entire detector kernel. For the triplet it requires a separate estimate.
-/

@[expose] public section
noncomputable section
open Real Finset Filter Topology
namespace FCI.Box
open Fock Cooling

theorem decaying_derivative {f g : ℝ → ℝ} {b a u : ℝ} (hb : 0 ≤ b) (ha : 0 < a)
    (hd : ∀ s, HasDerivAt f (g s) s) (hu : Tendsto f atTop (𝓝 u))
    (he : ∀ s ≥ 0, |g s| ≤ b*attenuation a s) : |f 0-u| ≤ b/a := by
  have hh (s) : HasDerivAt (fun v => b/a*(1-attenuation a v)) (b*attenuation a s) s := by
    have hx := (((hasDerivAt_exp (-a*s)).comp s
      ((hasDerivAt_id' s).const_mul (-a))).const_sub 1).const_mul (b/a)
    rw [show b*attenuation a s = b/a*(-(exp (-a*s)*(-a*1))) by
      unfold attenuation; field_simp]
    exact hx
  rw [abs_sub_comm]
  apply le_of_tendsto (hu.sub_const (f 0)).abs
  filter_upwards [eventually_ge_atTop 0] with t ht
  have hi : ‖f t-f 0‖ ≤ b/a*(1-attenuation a t) :=
    image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (f := fun s => f s-f 0) (f' := g)
      (fun s _ => ((hd s).sub_const _).continuousAt.continuousWithinAt)
      (fun s _ => ((hd s).sub_const _).hasDerivWithinAt)
      (by simp [attenuation]) hh
      (fun s hs => by rw [Real.norm_eq_abs]; exact he s hs.1) (Set.right_mem_Icc.mpr ht)
  rw [Real.norm_eq_abs] at hi
  exact hi.trans (mul_le_of_le_one_right (div_nonneg hb ha.le)
    (sub_le_self _ (attenuation_pos ..).le))

def LocalRates.factor (P : LocalRates) (q : ℕ) := P.cost q / (P.ν/2)

theorem LocalRates.factor_nn (P : LocalRates) (q : ℕ) : 0 ≤ P.factor q :=
  div_nonneg (P.cost_nn _) (half_pos P.decay).le

variable {L H : ℕ} [NeZero L] [NeZero H] {p : Pulse (Space L H)}
    {P : LocalRates} {V : Submodule ℂ (Space L H)}
    {l N : ℝ} {Y : Cell L H → EndC L H}

theorem LocalCooling.form_comparison (h : LocalCooling P p) (hd : Dark p V)
    (hy : Tests V P.ν l N Y) (q : ℕ) (v : Space L H) :
    |(∑ x, Cooling.val (Y x) v) - ∑ x, p.limit (Y x) v| ≤
      P.factor q * l^(q+8) * N * loadTotal V P.ν q v * √(Cooling.val p.rate v) := by
  have hf (s : ℝ) := HasDerivAt.fun_sum (u := univ)
    (fun x _ => h.mix.gap.transient_derivative (Y x) v s)
  have ht := tendsto_finsetSum univ (fun x _ => h.mix.gap.tends (Y x) v)
  have hn := (hy 0).1.nn
  have hl := zero_le_one.trans (hy 0).1.one
  have hp := P.cost_nn q
  have hx := loadTotal_nn V P.ν q v
  have he := decaying_derivative (b := P.cost q*l^(q+8)*N*loadTotal V P.ν q v*√(Cooling.val p.rate v)) (by positivity) (half_pos P.decay)
    hf ht (fun s hs => (abs_sum_le_sum_abs _ _).trans (h.form_decay hd hy hs q v))
  simp only [Pulse.initial,one_apply_eq_self] at he
  refine he.trans_eq ?_
  unfold LocalRates.factor
  ring

end FCI.Box
