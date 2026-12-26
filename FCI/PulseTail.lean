module

public import FCI.PulseCross

/-!
# A norm bound on the remaining time dependence
-/

@[expose] public section
noncomputable section
open Real
namespace FCI.Cooling
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {A : Obs E} {M : ℝ}

theorem val_neg (A : Obs E) (v : E) : val (-A) v = -val A v := by simp [val,inner_neg_right]

theorem BoundedBy.neg (h : BoundedBy A M) : BoundedBy (-A) M :=
  fun v => by rw [val_neg,abs_neg]; exact h v

namespace Pulse
variable [FiniteDimensional ℂ E] {p : Pulse E} {γ a t s : ℝ}

def budget (p : Pulse E) (γ M : ℝ) (v : E) :=
  M*‖v‖^2 + (2*M/γ)*val p.rate v

theorem Gapped.upper (h : Gapped p γ a) (hb : BoundedBy A M) (hM : 0 ≤ M)
    (hz : ∀ v, p.rate v = 0 → val A v ≤ 0) (ht : 0 ≤ t) (v : E) :
    val (p.run t A) v ≤ exp (-(a/2*t)) * p.budget γ M v := by
  let r := exp (-(a/2*t))
  have hr : 0 < r := exp_pos _
  have hr' : r ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg (half_pos h.speed).le ht))
  have hr2 : exp (-a*t) = r^2 := by unfold r; rw [sq,← exp_add]; ring_nf
  have hw (w) : val ((r:ℂ) • A) w ≤
      val (((M*r^2:ℝ):ℂ) • (1:Obs E) + ((2*M/γ:ℝ):ℂ) • p.rate) w := by
    rw [val_smul,val_add,val_smul,val_one,val_smul]
    exact h.cross hb hM hz ⟨hr.le,hr'⟩ w
  have he := p.mono ht hw v
  simp only [map_smul,map_add,p.unital,val_smul,val_add,val_one] at he
  have hd := h.decay t ht v
  rw [hr2] at hd
  apply le_of_mul_le_mul_left _ hr
  refine he.trans ((add_le_add_right
    (mul_le_mul_of_nonneg_left hd (div_nonneg (by positivity) h.pos.le)) _).trans_eq ?_)
  change _ = r*(r*p.budget γ M v)
  unfold budget
  ring

theorem Gapped.tail (h : Gapped p γ a) (ht : 0 ≤ t) (hs : t ≤ s) (A : Obs E) (v : E) :
    |val (p.run s A) v - val (p.run t A) v| ≤
      exp (-(a/2*t)) * p.budget γ (‖A‖+‖A‖) v := by
  let B := p.run (s-t) A - A
  have hb : BoundedBy B (‖A‖+‖A‖) :=
    ((val_bound A).run p (sub_nonneg.mpr hs)).sub (val_bound A)
  have hz (w : E) (hw : p.rate w = 0) : val B w = 0 := by
    rw [show B = p.run (s-t) A - A from rfl,val_sub,p.stationary hw,sub_self]
  have he : p.run t B = p.run s A - p.run t A := by
    rw [show B = p.run (s-t) A - A from rfl,map_sub,← mul_apply_eq_comp,← compose,add_sub_cancel]
  have hm : 0 ≤ ‖A‖+‖A‖ := by positivity
  have h₁ := h.upper hb hm (fun w hw => (hz w hw).le) ht v
  have h₂ := h.upper hb.neg hm (fun w hw => by rw [val_neg,hz w hw,neg_zero]) ht v
  rw [map_neg,val_neg] at h₂
  rw [← val_sub,← he]
  exact abs_le.mpr ⟨neg_le.mp h₂,h₁⟩

end Pulse
end FCI.Cooling
