module

public import FCI.LoadControl

/-!
# Closing the local form estimate by a quadratic inequality
-/

@[expose] public section
noncomputable section
open Finset Real
namespace FCI.Box
open Fock Cooling

theorem scale_absorb {u b K F a : ℝ} (hk : 0 < K) (ha : 0 ≤ a)
    (h : u^2 ≤ K*(b+F*u*√a)) :
    b+F*u*√a ≤ 2*b+K*F^2*a := by
  apply le_of_mul_le_mul_left _ hk
  have he := sq_nonneg (u-K*F*√a)
  rw [sub_sq,mul_pow,sq_sqrt ha] at he
  linarith only [he,h]

def LocalRates.overhead (P : LocalRates) (q : ℕ) := scaleSum q*(P.factor q)^2

theorem LocalRates.overhead_nn (P : LocalRates) (q : ℕ) : 0 ≤ P.overhead q :=
  mul_nonneg (scaleSum_pos q).le (sq_nonneg _)

variable {L H : ℕ} [NeZero L] [NeZero H]

def TerminalBound (p : Pulse (Space L H)) (V : Submodule ℂ (Space L H))
    (ν : ℝ) (q : ℕ) (v : Space L H) (b : ℝ) :=
  ∀ (l M : ℝ) (Y : Cell L H → EndC L H), Tests V ν l M Y →
    |∑ x, p.limit (Y x) v| ≤ b * l^(q+8) * M

variable {p : Pulse (Space L H)} {P : LocalRates} {V : Submodule ℂ (Space L H)}
    {v : Space L H} {b c ν : ℝ} {q : ℕ}

theorem FormBound.mono (h : FormBound V ν q v b) (he : b ≤ c) :
    FormBound V ν q v c := by
  intro l M Y hy
  exact (h _ _ _ hy).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (pow_nonneg (zero_le_one.trans (hy 0).1.one) _)) (hy 0).1.nn)

theorem LocalCooling.absorb (h : LocalCooling P p) (hd : Dark p V)
    (hq : 10 ≤ q) (hb : 0 ≤ b) (ht : TerminalBound p V P.ν q v b) :
    FormBound V P.ν q v (2*b + P.overhead q * Cooling.val p.rate v) := by
  let u := loadTotal V P.ν q v
  have hu : 0 ≤ u := loadTotal_nn ..
  have hf := P.factor_nn q
  have he : FormBound V P.ν q v (b + P.factor q*u*√(Cooling.val p.rate v)) := by
    intro l M Y hy
    have hi := (abs_sub_abs_le_abs_sub _ _).trans (h.form_comparison hd hy q v)
    have hj := ht _ _ _ hy
    unfold u
    linarith only [hi,hj]
  exact he.mono (scale_absorb (scaleSum_pos q) (p.rate_nn v)
    (he.load P.decay (by positivity) hq))

end FCI.Box
