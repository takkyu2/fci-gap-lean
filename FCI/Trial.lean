module

public import FCI.Calibration

/-!
# Quantification over the physical models in the uniform cost estimates

The index includes all states, with no norm, filling or band condition.
-/

@[expose] public section
noncomputable section
open Real Finset
open scoped ComplexConjugate
namespace FCI.Box
open Fock Jets _root_.FCI.Frame Estimate

structure Trial where
  L : ℕ
  H : ℕ
  posL : NeZero L
  posH : NeZero H
  t : Twist
  x : Cell L H
  v : Space L H

namespace Trial
attribute [local instance] Trial.posL Trial.posH

abbrev I (q : Trial) := Orb (Cell q.L q.H)

def f (q : Trial) : I q → ℂ → ℂ := localRow q.t q.x

theorem diff (q : Trial) (i : I q) : Differentiable ℂ (q.f i) := local_diff q.t q.x i

def index (s : Site) (k : Fin 2) (q : Trial) : I q := (land q.x s,k)
def upper (s : Site) (k : Fin 2) (q : Trial) : I q → ℂ := (1-lower q.L q.H q.t) (index s k q)

theorem rows (w : ℂ) : Rows (atJet f w) := by
  obtain ⟨r,h⟩ := some_rate
  refine ⟨fun n => ?_,fun q => anti _ _⟩
  obtain ⟨C,hC,hj⟩ := h.jets w n
  refine ⟨rowSum (r/2) C ^ 2,sq_nonneg _,fun q u => ?_⟩
  have hu : Rooted (r/2) C q.x (fun i => iteratedDeriv n (q.f i) w) := hj q.t q.x
  exact hu.mode_sq (half_pos h.pos) hC u

def readout (s : Site) :
    Readout (atJet f (Z s)) (index s 0) (index s 1) (upper s 0) (upper s 1) where
  c₀ q := undo q.t q.x s 0
  c₁ q := undo q.t q.x s 1
  c₂ q := -undo q.t q.x s 1 * conj (Z s)
  B := max (undoSize s 0) (max (undoSize s 1) (undoSize s 1 * ‖Z s‖))
  b₀ q := by rw [undo_norm]; exact le_max_left ..
  b₁ q := by rw [undo_norm]; exact le_max_of_le_right (le_max_left ..)
  b₂ q := by
    rw [norm_mul,norm_neg,undo_norm,Complex.norm_conj]
    exact le_max_of_le_right (le_max_right ..)
  zero q := read_zero q.t q.x s
  one q := read_one q.t q.x s

def bill (b : Scan) (s : Site) (q : Trial) :=
  siteError q.t q.v (land q.x s) +
  if b = .two then ‖iteratedDeriv 2 (probe .three q.t q.v q.x) (Z s)‖^2 else 0

theorem site_le (b : Scan) (s : Site) (q : Trial) :
    siteError q.t q.v (land q.x s) ≤ bill b s q :=
  le_add_of_nonneg_right (by split <;> positivity)

theorem paid (b : Scan) (s : Site) :
    Paid b (atJet f (Z s)) (index s 0) (index s 1) (upper s 0) (upper s 1) Trial.v (bill b s) := by
  constructor
  · refine ⟨exp (2*‖Z s‖^2),(exp_pos _).le,fun q => ?_⟩
    change ‖probe .two q.t q.v q.x (Z s)‖^2 ≤ _
    rw [probe_sample]
    exact mul_le_mul_of_nonneg_left ((site_sample ..).trans (site_le b s q)) (exp_pos _).le
  · rintro rfl
    refine ⟨1,zero_le_one,fun q => ?_⟩
    rw [one_mul,bill,ite_eq_left rfl,probe,Scan.iter _ (local_diff _ _)]
    exact le_add_of_nonneg_left (site_nn ..)
  · refine ⟨1,zero_le_one,fun q => ?_⟩
    rw [one_mul]
    exact (site_leak q.t q.v (land q.x s) 0).trans (site_le b s q)
  · refine ⟨1,zero_le_one,fun q => ?_⟩
    rw [one_mul]
    exact (site_leak q.t q.v (land q.x s) 1).trans (site_le b s q)
  · refine ⟨3,by norm_num,fun q => ?_⟩
    exact (double_site q.t q.v (land q.x s)).trans
      (mul_le_mul_of_nonneg_left (site_le b s q) (by norm_num))

end Trial
end FCI.Box
