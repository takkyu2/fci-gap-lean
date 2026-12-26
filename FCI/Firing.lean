module

public import FCI.Button
public import FCI.Wall

/-!
# Sum of the single-patch tests, normalised by the radius squared

Their sum acts on scalar expectations. The tests are alternatives, not
a schedule of successive replacements.
-/

@[expose] public section
noncomputable section
open Finset
namespace FCI.Box
open Fock Grid

variable {L H N n : ℕ}

abbrev Action (L H : ℕ) := Drive (Orb (Cell L H))

theorem eval_sum {I : Type} (s : Finset I) (G : Action L H)
    (f : I → Space L H → ℝ) (v : Space L H) :
    G (fun w => ∑ i ∈ s, f i w) v = ∑ i ∈ s, G (f i) v := by
  rw [show (fun w => ∑ i ∈ s, f i w) = ∑ i ∈ s, f i by funext w; exact (Finset.sum_apply w s f).symm,
    map_sum]
  exact Finset.sum_apply v s _

theorem eval_smul (a : ℝ) (G : Action L H) (f : Space L H → ℝ) (v : Space L H) :
    G (fun w => a * f w) v = a * G f v := by
  change G (a • f) v = _
  rw [map_smul]
  rfl

def qfield (f : Cell L H → Word L H) (v : Space L H) := ∑ x, qword (f x) v

theorem qfield_reg (f : Cell L H → Word L H) : Regular (qfield f) :=
  Regular.sum _ fun _ _ => Regular.op _

theorem qfield_nn (f : Cell L H → Word L H) (v : Space L H) : 0 ≤ qfield f v :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem field_sense (b : Scan) (U : Finset ℂ) (t : Twist) (v : Space L H) :
    sense U b t v = ∑ c ∈ U, qfield (button b t c) v := by
  simp only [sense,qfield,qword,button_read]

theorem field_one {U : Finset ℂ} {c : ℂ} (b : Scan) (hc : c ∈ U) (t : Twist) (v : Space L H) :
    qfield (button b t c) v ≤ sense U b t v := by
  rw [field_sense]
  exact single_le_sum (f := fun z => qfield (button b t z) v) (fun _ _ => qfield_nn ..) hc

variable [NeZero L] [NeZero H] {P : Envelope} {b : Scan} {U : Finset ℂ}
    {t : Twist} {c : ℂ}

structure Firing (P : Envelope) (U : Finset ℂ) (b : Scan) (t : Twist) (N L H : ℕ)
    [NeZero L] [NeZero H] : Prop where
  cal : Calibrated P U
  filling : L*H = 3*N
  size : 36 < L*H

namespace Firing

variable (a : Firing P U b t N L H)

include a in
theorem exists_test (hc : c ∈ U) (j : ℕ) (u : Cell L H) :
    Nonempty (Shot P t N u (patch c (land u) j) (button b t c u)) :=
  ⟨Shot.make t a.filling a.size _ (a.cal.buttons b t (mem_insert_of_mem hc) u)
    (button_scaled ..)⟩

def act (a : Firing P U b t N L H) (c : ℂ) (j : ℕ) (u : Cell L H) : Action L H :=
  if hc : c ∈ U then (Classical.choice (a.exists_test hc j u)).act else 0

theorem shot (hc : c ∈ U) (j : ℕ) (u : Cell L H) :
    ∃ s : Shot P t N u (patch c (land u) j) (button b t c u), a.act c j u = s.act :=
  ⟨_,dite_eq_left hc⟩

def mixAct (n : ℕ) (c : ℂ) : Action L H :=
  ∑ u, ∑ j ∈ shells n, Grid.factor j • a.act c j u

def drive (n : ℕ) : Action L H :=
  (P.τ * (radius n)^2)⁻¹ • ∑ c ∈ U, a.mixAct n c

theorem mix_apply (n : ℕ) (c : ℂ) (f : Space L H → ℝ) (v : Space L H) :
    a.mixAct n c f v = ∑ u, ∑ j ∈ shells n, Grid.factor j * a.act c j u f v := by
  simp only [mixAct,LinearMap.sum_apply,Finset.sum_apply,LinearMap.smul_apply,Pi.smul_apply,
    smul_eq_mul]

theorem drive_apply (n : ℕ) (f : Space L H → ℝ) (v : Space L H) :
    a.drive n f v = (P.τ * (radius n)^2)⁻¹ * ∑ c ∈ U, a.mixAct n c f v := by
  simp only [drive,LinearMap.sum_apply,Finset.sum_apply,LinearMap.smul_apply,Pi.smul_apply,
    smul_eq_mul]

theorem minimum (n : ℕ) : MinimumRule (a.drive n) := by
  have hp := P.τpos
  apply MinimumRule.smul _ (by positivity)
  refine MinimumRule.sum _ fun c hc => MinimumRule.sum _ fun u _ =>
    MinimumRule.sum _ fun j _ => MinimumRule.smul ?_ (factor_pos j).le
  obtain ⟨s,hs⟩ := a.shot hc j u
  rw [hs]
  exact s.rule

theorem charge (hn : 0 < n) (v : Space L H) :
    a.drive n (signed N) v ≤ -((radius n)^2)⁻¹ * reward U b n t v := by
  have hp := P.τpos
  have hr := radius_pos hn
  rw [drive_apply]
  have he : ∑ c ∈ U, a.mixAct n c (signed N) v ≤ -P.τ * reward U b n t v := by
    rw [reward,mul_sum]
    refine sum_le_sum fun c hc => ?_
    rw [mix_apply,sum_comm,payment,mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [mul_left_comm,yieldAt,mul_sum,mul_sum]
    refine sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (factor_pos _).le
    obtain ⟨s,hs⟩ := a.shot hc j u
    rw [hs]
    simpa only [gain,qword,button_length,button_read] using s.charge v
  apply (mul_le_mul_of_nonneg_left he (by positivity)).trans
  exact le_of_eq (by field_simp)

end Firing

end FCI.Box
