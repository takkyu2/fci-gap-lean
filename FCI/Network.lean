module

public import FCI.DuhamelBound

/-!
# Comparison on a finite system of overlapping generators

The far generator is contractive. The individual increments need not
generate positive maps. A weighted row estimate supplies the speed.
-/

@[expose] public section
noncomputable section
open Real Finset Filter Topology
namespace FCI.Cooling

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {I : Type*} {G : Obs X} {K D : I → Obs X} {S : I → Finset I}

structure Network (G : Obs X) (K D : I → Obs X) (S : I → Finset I) : Prop where
  full : Contractive G
  distal : ∀ i, Contractive (D i)
  split : ∀ i, G-D i = ∑ j ∈ S i, K j
  far : ∀ i, Commute (K i) (D i)

namespace Network
variable {w : I → ℝ} {v t : ℝ} {x : X}

def Envelope (G : Obs X) (K : I → Obs X) (w : I → ℝ) (v : ℝ) (x : X) (C : ℝ) :=
  ∀ i, ∀ s ≥ (0:ℝ), ‖K i (evolve G s x)‖ ≤ C*w i*exp (2*v*s)

omit [CompleteSpace X] in
theorem source (h : Network G K D S) (i : I) (y : X) :
    ‖K i (G y) - D i (K i y)‖ ≤ ‖K i‖*(∑ j ∈ S i, ‖K j y‖) := by
  have he : D i (K i y) = K i (D i y) := by
    rw [← mul_apply_eq_comp,← (h.far i).eq,mul_apply_eq_comp]
  rw [he,← map_sub,← sub_apply,h.split,sum_apply]
  exact ((K i).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _))

theorem improve (h : Network G K D S)
    (hi : ∀ i, ‖K i x‖ ≤ w i) (hw : ∀ i, ‖K i‖ * (∑ j ∈ S i, w j) ≤ v * w i)
    {C : ℝ} (hc : 0 ≤ C) (he : Envelope G K w v x (1+C)) :
    Envelope G K w v x (1+C/2) := by
  intro i t ht
  have hp : 0 ≤ w i := (norm_nonneg _).trans (hi i)
  have hv : 0 ≤ v*w i := le_trans (mul_nonneg (norm_nonneg _)
    (sum_nonneg fun j _ => (norm_nonneg _).trans (hi j))) (hw i)
  refine (h.distal i).test ht (K i) G x
    ((hi i).trans (le_mul_of_one_le_left hp (by linarith))) ?_
  intro s hs
  refine (h.source i _).trans ((mul_le_mul_of_nonneg_left
    (sum_le_sum fun j _ => he j s hs.1) (norm_nonneg _)).trans ?_)
  rw [← sum_mul,← mul_sum]
  have hb := mul_le_mul_of_nonneg_right (hw i) (show 0 ≤ (1+C)*exp (2*v*s) by positivity)
  linarith only [hb,mul_nonneg hv (exp_pos (2*v*s)).le]

omit [CompleteSpace X] in
theorem start [Finite I] (h : Network G K D S)
    (hv : 0 ≤ v) (hi : ∀ i, ‖K i x‖ ≤ w i)
    (hw : ∀ i, w i = 0 → K i = 0) :
    ∃ C ≥ (0:ℝ), Envelope G K w v x (1+C) := by
  have h0 (i : I) : ∀ᶠ C : ℝ in atTop, ‖K i‖*‖x‖ ≤ (1+C)*w i := by
    have hi' := (norm_nonneg _).trans (hi i)
    rcases hi'.eq_or_lt with he|he
    · exact Eventually.of_forall fun C => by simp [hw i he.symm,← he]
    filter_upwards [eventually_ge_atTop (‖K i‖*‖x‖/w i)] with C hc
    exact ((div_le_iff₀ he).mp hc).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
      zero_le_one) he.le)
  obtain ⟨C,hc,hC⟩ := ((eventually_ge_atTop (0:ℝ)).and (eventually_all.mpr h0)).exists
  refine ⟨C,hc,fun i s hs => ?_⟩
  refine ((K i).le_opNorm _).trans ((mul_le_mul_of_nonneg_left (h.full s hs x)
    (norm_nonneg _)).trans ((hC i).trans ?_))
  exact le_mul_of_one_le_right ((by positivity : 0 ≤ ‖K i‖*‖x‖).trans (hC i))
    (Real.one_le_exp_iff.mpr (by positivity))

theorem propagation [Finite I] (h : Network G K D S)
    (hv : 0 ≤ v) (hi : ∀ i, ‖K i x‖ ≤ w i)
    (hn : ∀ i, w i = 0 → K i = 0)
    (hw : ∀ i, ‖K i‖ * (∑ j ∈ S i, w j) ≤ v * w i)
    (i : I) (ht : 0 ≤ t) : ‖K i (evolve G t x)‖ ≤ w i * exp (2*v*t) := by
  obtain ⟨C,hc,h₀⟩ := h.start hv hi hn
  have he (n : ℕ) : Envelope G K w v x (1+C*(1/2)^n) := by
    induction n with
    | zero => simpa using h₀
    | succ n ih =>
      rw [pow_succ,← mul_assoc,show C*(1/2)^n*(1/2) = C*(1/2)^n/2 by ring]
      exact h.improve hi hw (by positivity) ih
  have hm := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hh := ((((hm.const_mul C).const_add 1).mul_const (w i)).mul_const (exp (2*v*t)))
  simpa using ge_of_tendsto hh (Eventually.of_forall fun n => he n i t ht)

end Network
end FCI.Cooling
