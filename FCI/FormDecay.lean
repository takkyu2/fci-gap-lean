module

public import FCI.LocalRates

/-!
# Exponential time decay for the sum of generator forms

The estimate is linear in the sum-of-squares load to the power one half.
This is the inequality that will allow a uniform bootstrap.
-/

@[expose] public section
noncomputable section
open Real Finset
namespace FCI.Box
open Fock Cooling

variable {L H : ℕ} [NeZero L] [NeZero H] {p : Pulse (Space L H)}
    {P : LocalRates} {V : Submodule ℂ (Space L H)}
    {l N t : ℝ} {Y : Cell L H → EndC L H}

theorem loadTotal_nn (V : Submodule ℂ (Space L H)) (ν : ℝ) (q : ℕ) (v : Space L H) :
    0 ≤ loadTotal V ν q v := sqrt_nonneg _

theorem LocalCooling.transient (h : LocalCooling P p) (hd : Dark p V)
    (hy : Tests V P.ν l N Y) (ht : 0 ≤ t) :
    Tests V P.ν (l+P.shift+t) (transientCost P.r₀ P.D P.C*l^4*N*attenuation P.ν t)
      (fun x => p.transient t (Y x)) := by
  intro x
  exact ⟨h.mix.transient_tail P.time (hy x).1 ht,
    fun w hw => h.mix.gap.transient_kill (hd w hw) ((hy x).2.1 w hw) _,
    h.mix.gap.transient_star (hy x).2.2 t⟩

theorem LocalCooling.form_decay (h : LocalCooling P p) (hd : Dark p V)
    (hy : Tests V P.ν l N Y) (ht : 0 ≤ t) (q : ℕ) (v : Space L H) :
    (∑ x, |Cooling.val (p.gen (p.transient t (Y x))) v|) ≤
      P.cost q * l^(q+8) * N * loadTotal V P.ν q v *
        √(Cooling.val p.rate v) * attenuation (P.ν/2) t := by
  obtain ⟨b⟩ := h.jumps
  have ha := h.transient hd hy ht
  have ht' := (ha 0).1
  have hl := (hy 0).1.one
  have hn := (hy 0).1.nn
  refine (b.family_form hd P.decay P.space ht'.one ht'.nn P.size
    (fun x => (ha x).1) (fun x => (ha x).2.1) (fun x => (ha x).2.2) q v).trans ?_
  have he := momentTime_bound P.decay P.shift_pos.le hl ht (show 0 < q+4 by omega)
  have hh : 0 ≤ 6*transientCost P.r₀ P.D P.C * l^4*N*P.M*√P.W*
      commTotal P.ν q * loadTotal V P.ν q v * √(Cooling.val p.rate v) := by
    have := transientCost_pos (r := P.r₀) (D := P.D) P.ceiling
    have := P.size
    have := commTotal_nn P.ν q
    have := loadTotal_nn V P.ν q v
    positivity
  have hm := mul_le_mul_of_nonneg_left he hh
  unfold LocalRates.cost
  rw [show q+8 = q+4+4 by omega,pow_add l (q+4)]
  exact le_trans (le_of_eq (by ring)) (hm.trans_eq (by ring))

end FCI.Box
