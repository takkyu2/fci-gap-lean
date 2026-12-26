module

public import FCI.Bose.Pour.Controls

/-!
# Summing the patch variations over detectors, offsets, and radii
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Pour
open Fock Box Grid
open _root_.FCI.Frame (Site Z)
variable {L H N n j : ℕ} {U : Finset ℂ} {P : Envelope} {t : Twist} {c : ℂ}

def pool (f : Cell L H → Word L H) (v : Space L H) := ∑ x, readout (f x) v

theorem pool_reg (f : Cell L H → Word L H) : Form (pool f) :=
  Form.sum _ fun _ _ => Form.op _

theorem pool_nn (f : Cell L H → Word L H) (v : Space L H) : 0 ≤ pool f v :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem field_sense (U : Finset ℂ) (t : Twist) (v : Space L H) :
    sense U t v = ∑ c ∈ U, pool (sensor t c) v := by
  simp only [sense,pool,readout,sensor_read]

theorem field_one {U : Finset ℂ} {c : ℂ} (hc : c ∈ U) (t : Twist) (v : Space L H) :
    pool (sensor t c) v ≤ sense U t v := by
  rw [field_sense]
  exact single_le_sum (f := fun z => pool (sensor t z) v) (fun _ _ => pool_nn ..) hc

variable [NeZero L] [NeZero H] {P : Envelope} {U : Finset ℂ}
    {t : Twist} {c : ℂ}

structure RefillData (P : Envelope) (U : Finset ℂ) (t : Twist) (N L H : ℕ)
    [NeZero L] [NeZero H] : Prop where
  cal : Controls P U
  filling : L*H = 2*N
  size : 3 ≤ N

namespace RefillData

variable (a : RefillData P U t N L H)

include a in
theorem exists_test (hc : c ∈ U) (j : ℕ) (u : Cell L H) :
    Nonempty (Event P t N u (region u j) (sensor t c u)) := by
    obtain ⟨g,hg,hn,he⟩ := supply a.filling a.size t (region u j)
    exact ⟨g,a.cal.sensors t hc u,hg,hn,he⟩

def act (a : RefillData P U t N L H) (c : ℂ) (j : ℕ) (u : Cell L H) : Action L H :=
  if hc : c ∈ U then (Classical.choice (a.exists_test hc j u)).act else 0

theorem shot (hc : c ∈ U) (j : ℕ) (u : Cell L H) :
    ∃ s : Event P t N u (region u j) (sensor t c u), a.act c j u = s.act :=
  ⟨_,dite_eq_left hc⟩

def mixAct (n : ℕ) (c : ℂ) : Action L H :=
  ∑ u, ∑ j ∈ shells n, Grid.factor j • a.act c j u

def drive (n : ℕ) : Action L H :=
  ((Grid.radius n)^2)⁻¹ • ∑ c ∈ U, a.mixAct n c

theorem mix_apply (n : ℕ) (c : ℂ) (f : Space L H → ℝ) (v : Space L H) :
    a.mixAct n c f v = ∑ u, ∑ j ∈ shells n, Grid.factor j * a.act c j u f v := by
  simp only [mixAct,LinearMap.sum_apply,Finset.sum_apply,LinearMap.smul_apply,Pi.smul_apply,
    smul_eq_mul]

theorem drive_apply (n : ℕ) (f : Space L H → ℝ) (v : Space L H) :
    a.drive n f v = ((Grid.radius n)^2)⁻¹ * ∑ c ∈ U, a.mixAct n c f v := by
  simp only [drive,LinearMap.sum_apply,Finset.sum_apply,LinearMap.smul_apply,Pi.smul_apply,
    smul_eq_mul]

theorem minimum (n : ℕ) : FormRule (a.drive n) := by
  apply FormRule.smul _ (by positivity)
  refine FormRule.sum _ fun c hc => FormRule.sum _ fun u _ =>
    FormRule.sum _ fun j _ => FormRule.smul ?_ (factor_pos j).le
  obtain ⟨s,hs⟩ := a.shot hc j u
  rw [hs]
  exact s.rule

theorem charge (hn : 0 < n) (v : Space L H) :
    a.drive n (signed N) v ≤ -((Grid.radius n)^2)⁻¹ * reward U n t v := by
  have hr := radius_pos hn
  rw [drive_apply]
  have he : ∑ c ∈ U, a.mixAct n c (signed N) v ≤ -reward U n t v := by
    rw [reward,← sum_neg_distrib]
    refine sum_le_sum fun c hc => ?_
    rw [mix_apply,sum_comm,credit,← sum_neg_distrib]
    refine sum_le_sum fun j _ => ?_
    rw [earning,← mul_neg,← sum_neg_distrib,mul_sum]
    refine sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (factor_pos _).le
    obtain ⟨s,hs⟩ := a.shot hc j u
    rw [hs]
    exact shot_charge t u c _ s.unit s.count v
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by ring)

end RefillData

end FCI.Bose.Pour
