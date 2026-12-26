module

public import FCI.Bose.Loss.Debt
public import FCI.Bose.Loss.Gap

/-!
# A time-independent charge-loss estimate in units of the initial energy
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Loss
open Box Canonical Cap Hol
variable {L H K k n : ℕ} [NeZero L] [NeZero H] {P : Envelope} {t : Twist}
    {f : Cell L H → ℝ} {x y : Cell L H} {S : Finset (SiteId L H)}
    {r R ε : ℝ} {i j : SiteId L H} {v : Full L H K}
open Screen
variable {a : ℝ} {G : Grid L H k t}
variable {p : Design}
open Cooling
namespace Buffer
variable (b : Buffer p ε)

def bound := (b.chargeCap:ℝ)+2

theorem bound_pos : 0 < b.bound := by unfold bound; positivity

theorem loss (N : ℕ) (t : Twist) (v : p.space L H) :
    val ((b.bath L H t).gen (deficits _ _ N)) v ∈ Set.Icc 0
      (b.bound*val (b.bath L H t).rate v) := by
  rw [b.exact_loss,Pulse.rate_val]
  refine ⟨sum_nonneg fun _ _ => by positivity,?_⟩
  change _ ≤ b.bound*(∑ z : b.Idx L H t, 1*‖b.composed z v‖^2)
  rw [mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [one_mul,bound]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast b.amount_le z) (sq_nonneg _)

def costBound := b.bound/(1/100-ε)

theorem charge (hl : p.minimum ≤ L) (hh : p.minimum ≤ H) (he : ε < 1/100)
    (N : ℕ) (t : Twist) {s : ℝ} (hs : 0 ≤ s) (v : p.space L H) :
    val ((b.bath L H t).run s (deficits _ _ N)) v - val (deficits _ _ N) v ∈
      Set.Icc 0 (b.costBound * Cap.fee p.a t v) := by
  rw [←b.rate_val]
  let q := b.bath L H t
  exact ⟨sub_nonneg.mpr (q.increases hs (fun u => (b.loss N t u).1) v),
    sub_le_iff_le_add'.mpr (q.cost hs (sub_pos.mpr he) b.bound_pos.le q.rate_nn
      (b.dissipation hl hh t) (fun u => (b.loss N t u).2) v)⟩

theorem stationary_iff (t : Twist) (v : p.space L H) :
    (b.bath L H t).rate v = 0 ↔
      ∃ ψ : Space L H, includeSpin p.buffer ψ = v ∧ spinCost t ψ = 0 := by
  rw [←p.vacuum,←b.rate_apply]
  constructor
  · intro h; rw [h,ip,inner_zero_right,Complex.zero_re]
  intro hv
  apply ext_inner_left ℂ
  intro w
  rw [inner_zero_right,Pulse.rate_inner]
  refine sum_eq_zero fun z _ => ?_
  have hh : val (b.bath L H t).rate v = 0 := hv
  rw [Pulse.rate_val] at hh
  have hz := (sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg ((b.bath L H t).pos j)
    (sq_nonneg ‖(b.bath L H t).op j v‖))).mp hh z (mem_univ z)
  rw [mul_eq_zero,sq_eq_zero_iff,norm_eq_zero] at hz
  rcases hz with hz | hz
  · rw [hz,Complex.ofReal_zero,zero_mul]
  rw [hz,inner_zero_right,mul_zero]

end Buffer

end FCI.Bose.Loss
