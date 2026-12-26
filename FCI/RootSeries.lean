module

public import FCI.FilterLocal
public import FCI.ShellTest
public import FCI.SmallGlobal

/-!
# Turning stretched exponential approximants into a finite interaction
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset Filter Topology Metric Real
namespace FCI.Radius
open Cooling
open Box Screen Fock Flow

variable {L H : ℕ} [NeZero L] [NeZero H] {r V M N R D : ℝ} {x y c : Cell L H}
  {A B K : EndC L H} {S T : Finset (Cell L H)}

variable {ν : ℝ}

theorem root_region (hr : 0 < r) (hR : 0 ≤ R) :
    (Scale.rooted L H hr).region x R = inside x (R^2) := by
  ext y
  rw [Scale.mem]
  change √(sep x y) ≤ R ↔ _
  simp only [sqrt_le_iff,hR,true_and,inside,mem_filter,mem_univ]

def packing (ν : ℝ) := 2*exp (2*ν)/(1-exp (-(ν/2)))

theorem packing_pos (hv : 0 < ν) : 0 < packing ν :=
  div_pos (by positivity) (sub_pos.mpr (exp_lt_one_iff.mpr (by linarith)))

def runningCost (M ν : ℝ) (n : ℕ) := M*packing ν * (1-exp (-(ν/2)*n))

theorem cost_step (hv : 0 < ν) (M : ℝ) (n : ℕ) :
    runningCost M ν n + 2*M*exp (-(ν/2)*n + 2*ν) = runningCost M ν (n+1) := by
  have he : packing ν * (1-exp (-(ν/2))) = 2*exp (2*ν) :=
    div_mul_cancel₀ _ (sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))).ne'
  unfold runningCost
  rw [Nat.cast_succ,mul_add (-(ν/2)),mul_one,exp_add,exp_add]
  linarith only [congrArg (fun z => M*exp (-(ν/2)*n)*z) he]

theorem root_approx (hv : 0 < ν) (ha : SqrtTail x 0 ν 1 M A) (n : ℕ)
    (hb : Supported (sites (inside x (((n:ℝ)+1)^2))) 0 B)
    (he : ‖A-B‖ ≤ M*exp (-ν*n)) :
    Series (Scale.rooted L H (show 0 < ν/8 by positivity)) x (runningCost M ν (n+1)) B := by
  let d := Scale.rooted L H (show 0 < ν/8 by positivity)
  have step (n : ℕ) {Z : EndC L H}
      (hz : Supported (sites (inside x (((n:ℝ)+1)^2))) 0 Z)
      (hu : ‖Z‖ ≤ 2*M*exp (-ν*(n-1:ℝ))) :
      Series d x (2*M*exp (-(ν/2)*n+2*ν)) Z := by
    have hi : Supported (sites (d.region x (n+1))) 0 Z := by
      rw [show d.region x (n+1) = inside x (((n:ℝ)+1)^2) from root_region _ (by positivity)]
      exact hz
    refine (Series.atom (d := d) (R := n+1) (by positivity) hi).mono
      ((mul_le_mul_of_nonneg_right hu (exp_pos _).le).trans ?_)
    rw [mul_assoc,← exp_add]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) ha.nn)
    rw [exp_le_exp]
    linarith only [hv]
  induction n generalizing B with
  | zero =>
    rw [← cost_step hv,show runningCost M ν 0 = 0 by simp [runningCost],zero_add]
    apply step 0 hb
    rw [Nat.cast_zero,mul_zero,exp_zero,mul_one] at he
    rw [Nat.cast_zero,zero_sub,neg_mul_neg,mul_one]
    refine le_trans ?_ (le_mul_of_one_le_right
      (mul_nonneg (by norm_num) ha.nn) (one_le_exp_iff.mpr hv.le))
    have hi := norm_le_norm_sub_add B A
    rw [norm_sub_rev] at hi
    linarith only [he,hi,ha.norm]
  | succ n ih =>
    obtain ⟨Y,hy,hy'⟩ := ha.approx ((n:ℝ)+1) (by simp)
    rw [add_sub_cancel_right,attenuation] at hy'
    have hh := ih hy hy'
    have hi := (d.monotone (x := x)
      (show (n:ℝ)+1 ≤ ((n+1:ℕ):ℝ)+1 by simp))
    rw [show d.region x _ = _ from root_region (R := (n:ℝ)+1) _ (by positivity),
      show d.region x _ = _ from root_region (R := ((n+1:ℕ):ℝ)+1) _ (by positivity)] at hi
    have hc := step (n+1) (hb.sub (hy.mono (sites_mono hi))) (by
      have hu := norm_sub_le_norm_sub_add_norm_sub B A Y
      rw [norm_sub_rev B A] at hu
      have hn := he.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left (show (n:ℝ) ≤ ((n+1:ℕ):ℝ) by simp)
          (neg_nonpos.mpr hv.le))) ha.nn)
      rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
      linarith only [hu,hn,hy'])
    rw [← cost_step hv]
    simpa only [add_sub_cancel] using hh.plus hc

theorem root_series (hv : 0 < ν) (ha : SqrtTail x 0 ν 1 M A) :
    Series (Scale.rooted L H (show 0 < ν/8 by positivity)) x (M*packing ν) A := by
  obtain ⟨n,hn⟩ := exists_nat_gt (√(2*(L+(H:ℝ))))
  have hi : 2*(L+(H:ℝ)) ≤ ((n:ℝ)+1)^2 := by
    exact (sqrt_le_iff.mp (hn.le.trans (le_add_of_nonneg_right zero_le_one))).2
  refine (root_approx hv ha n (B := A) (by rw [sites_cover x hi]; exact ha.global)
    (by rw [sub_self,norm_zero]; exact mul_nonneg ha.nn (exp_pos _).le)).mono ?_
  exact mul_le_of_le_one_right (mul_nonneg ha.nn (packing_pos hv).le)
    (sub_le_self _ (exp_pos _).le)

end FCI.Radius
