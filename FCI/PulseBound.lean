module

public import FCI.PulseDecay

/-!
# Contractivity for quadratic forms and stationarity on the kernel
-/

@[expose] public section
noncomputable section
open scoped InnerProductSpace
namespace FCI.Cooling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {A : Obs E} {M t : ℝ}

def BoundedBy (A : Obs E) (M : ℝ) := ∀ v, |val A v| ≤ M*‖v‖^2

theorem val_bound (A : Obs E) : BoundedBy A ‖A‖ := by
  intro v
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  rw [sq,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (A.le_opNorm v) (norm_nonneg _)

theorem BoundedBy.sub {B : Obs E} {K : ℝ} (h : BoundedBy A M) (k : BoundedBy B K) :
    BoundedBy (A-B) (M+K) := by
  intro v
  rw [val_sub,add_mul]
  exact (abs_sub _ _).trans (add_le_add (h v) (k v))

variable [FiniteDimensional ℂ E]

theorem BoundedBy.run (h : BoundedBy A M) (p : Pulse E) (ht : 0 ≤ t) :
    BoundedBy (p.run t A) M := by
  intro v
  have h₁ (w) : val (((-M:ℝ):ℂ) • (1:Obs E)) w ≤ val A w := by
    rw [val_smul,val_one,neg_mul]
    exact (abs_le.mp (h w)).1
  have h₂ (w) : val A w ≤ val ((M:ℂ) • (1:Obs E)) w := by
    rw [val_smul,val_one]
    exact (abs_le.mp (h w)).2
  exact abs_le.mpr ⟨by simpa only [map_smul,p.unital,val_smul,val_one,neg_mul] using p.mono ht h₁ v,
    by simpa only [map_smul,p.unital,val_smul,val_one] using p.mono ht h₂ v⟩

namespace Pulse
variable (p : Pulse E) {v : E}

theorem outcome_zero (hv : p.rate v = 0) (i : p.I) : p.a i = 0 ∨ p.op i v = 0 := by
  have hz := p.rate_val v
  rw [val,hv,inner_zero_right,Complex.zero_re] at hz
  have h := Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
    (f := fun j => p.a j * ‖p.op j v‖^2) (fun j _ => mul_nonneg (p.pos j) (sq_nonneg _))
  simpa only [mul_eq_zero,pow_eq_zero_iff (by decide : (2:ℕ) ≠ 0),norm_eq_zero] using
    (h.mp hz.symm i (Finset.mem_univ _))

theorem killed (hv : p.rate v = 0) (A : Obs E) : val (p.gen A) v = 0 := by
  have hh : val (p.gain A) v = 0 := by
    rw [gain_val]
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases p.outcome_zero hv i with h|h <;> simp [h,val]
  rw [gen_apply,val_sub,hh,val_smul,val_add]
  simp only [val,mul_apply_eq_comp,← p.rate_symm v,hv,map_zero,
    inner_zero_left,inner_zero_right,Complex.zero_re,add_zero,mul_zero,sub_zero]

theorem stationary (hv : p.rate v = 0) (A : Obs E) (t : ℝ) :
    val (p.run t A) v = val A v := by
  have hd (s : ℝ) : HasDerivAt (fun x => val (p.run x A) v) 0 s := by
    simpa only [p.killed hv] using p.derivative' A v s
  have he := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
    (fun x => (hd x).deriv) t 0
  simpa only [p.initial,one_apply_eq_self] using he

end Pulse
end FCI.Cooling
