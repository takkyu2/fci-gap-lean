module

public import FCI.PulseOrder

/-!
# Exponential decay and the integrated cost from two generator inequalities
-/

@[expose] public section
noncomputable section
open Real
namespace FCI.Cooling

theorem scalar_decay {f g : ℝ → ℝ} {a t : ℝ} (ht : 0 ≤ t)
    (hd : ∀ s, HasDerivAt f (g s) s)
    (hg : ∀ s ≥ 0, g s ≤ -a*f s) : f t ≤ exp (-a*t)*f 0 := by
  let F (x : ℝ) := exp (a*x)*f x
  have h (s) : HasDerivAt F (exp (a*s)*a*f s+exp (a*s)*g s) s := by
    simpa only [Function.comp_def,mul_one] using!
      ((hasDerivAt_exp (a*s)).comp s ((hasDerivAt_id' s).const_mul a)).mul (hd s)
  have hm : AntitoneOn F (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun s _ => (h s).continuousAt.continuousWithinAt)
      (fun s _ => (h s).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    rw [(h s).deriv,mul_assoc,← mul_add]
    exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (by linarith only [hg s (interior_subset hs)])
  have he := hm (show (0:ℝ) ∈ Set.Ici 0 from le_rfl) (show t ∈ Set.Ici 0 from ht) ht
  rw [neg_mul,exp_neg,← div_eq_inv_mul,le_div_iff₀ (exp_pos _),mul_comm (f t)]
  simpa only [F,mul_zero,exp_zero,one_mul] using he

namespace Pulse
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {A B : Obs E} {a t K : ℝ} (p : Pulse E)

theorem decay (ht : 0 ≤ t) (ha : ∀ u, val (p.gen A) u ≤ -a*val A u) (v : E) :
    val (p.run t A) v ≤ exp (-a*t) * val A v := by
  have he (s) (hs : 0 ≤ s) : val (p.run s (p.gen A)) v ≤ -a*val (p.run s A) v := by
    have h (w) : val (p.gen A) w ≤ val (((-a:ℝ):ℂ) • A) w := by rw [val_smul]; exact ha w
    simpa only [map_smul,val_smul] using p.mono hs h v
  simpa only [initial,one_apply_eq_self] using scalar_decay ht (p.derivative A v) he

theorem decreases (ht : 0 ≤ t) (ha : ∀ u, val (p.gen A) u ≤ 0) (v : E) :
    val (p.run t A) v ≤ val A v := by
  simpa using p.decay (a := 0) (A := A) ht (by simpa) v

theorem increases (ht : 0 ≤ t) (ha : ∀ u, 0 ≤ val (p.gen A) u) (v : E) :
    val A v ≤ val (p.run t A) v := by
  have hn (C : Obs E) (u : E) : val (-C) u = -val C u := by simp [val,inner_neg_right]
  simpa only [map_neg,hn,neg_le_neg_iff] using p.decreases (A := -A) ht (by simpa [hn]) v

theorem cost (ht : 0 ≤ t) (ha : 0 < a) (hK : 0 ≤ K)
    (hn : ∀ u, 0 ≤ val A u) (hd : ∀ u, val (p.gen A) u ≤ -a*val A u)
    (hc : ∀ u, val (p.gen B) u ≤ K*val A u) (v : E) :
    val (p.run t B) v ≤ val B v + K/a * val A v := by
  have he (u) : val (p.gen (B+((K/a:ℝ):ℂ) • A)) u ≤ 0 := by
    rw [map_add,map_smul,val_add,val_smul]
    refine (add_le_add (hc u) (mul_le_mul_of_nonneg_left (hd u) (by positivity))).trans ?_
    field_simp
    linarith
  have hh := p.decreases ht he v
  rw [map_add,map_smul,val_add,val_smul,val_add,val_smul] at hh
  exact (le_add_of_nonneg_right
    (mul_nonneg (div_nonneg hK ha.le) (p.positive ht hn v))).trans hh

end Pulse
end FCI.Cooling
