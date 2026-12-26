module

public import FCI.Bose.Loss.Amplitude
public import FCI.Bose.Loss.Body

/-!
# Binomial Kraus operators and attenuation of individual annihilators
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Loss
open Canonical Cap Hol
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : ℕ}
    {i j : ι} {v w : Ket ι K} {s u : Config ι K} {S T : Finset ι}
    {d e : ℤ} {A B : Act ι K} {a b : ℝ}

def valve (i : ι) (a : ℝ) (l : Digit K) := shift i l (amp a l)

theorem valve_body (hi : i ∈ S) (a : ℝ) (l : Digit K) :
    Body S l.val (valve i a l) := .atom hi (amp_grade a l)

theorem down_as_shift (K : ℕ) (i : ι) :
    down K i = shift i (1 : Digit K) (fun n => radical (n+1)) := by
  apply LinearMap.ext
  intro v
  apply PiLp.ext
  intro s
  simp [down_at,rootN,tick,shift_at,stepAt,radical]

theorem down_body (K : ℕ) (hi : i ∈ S) : Body S 1 (down K i) := by
  rw [down_as_shift]
  refine .atom hi ?_
  intro n hn
  by_cases he : n = Fin.last K
  · simp [he,radical] at hn
  rw [Fin.val_add_one,ite_eq_right he]
  simp

theorem mark_body (K : ℕ) (hi : i ∈ S) (f : ℕ → ℝ) : Body S 0 (mark K i f) := by
  have he : mark K i f = shift i (0 : Digit K) (fun n => (f n.val : ℂ)) := by
    apply LinearMap.ext
    intro v
    apply PiLp.ext
    intro s
    simp [mark_at,shift_at,stepAt]
  rw [he]
  exact .atom hi fun _ _ => by simp

theorem attenuate (i : ι) (ha : a ∈ Set.Icc (0:ℝ) 1) (l : Digit K) (v : Ket ι K) :
    down K i (valve i a l v) = (a:ℂ) • valve i a l (down K i v) := by
  apply PiLp.ext
  intro s
  rw [down_as_shift,valve,shift_at,shift_at,PiLp.smul_apply,smul_eq_mul,shift_at,shift_at,
    step_eq,step_eq,←mul_assoc,amp_next ha,add_right_comm s]
  ring

theorem attenuate_off (h : j ≠ i) (a : ℝ) (l : Digit K) (v : Ket ι K) :
    down K j (valve i a l v) = valve i a l (down K j v) := by
  rw [down_as_shift]
  exact commute_shift h ..

end FCI.Bose.Loss
