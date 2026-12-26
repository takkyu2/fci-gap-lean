module

public import FCI.Bose.Spin.FixedHall
public import FCI.FluxControl

/-!
# Finite-time locality for neutral spin disks
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Box Fock Cooling Screen Flow Flow.Resolution
open Box.Flux (Field Along Axis cell_bound phased Budget Terms total sum_bound total_bracket
    Square act field act_apply act_mul act_matrix field_along op_along along_variation
    Approximation approx_variation bracket_size curvature_scale propagation propagation_anti
    Control controls error_drop)
namespace Response

section
variable {L H : ℕ} [NeZero L] [NeZero H] {r R ρ δ η m b M ε : ℝ}
    {A B C D K J U : EndC L H} {x y : Cell L H} {V : Submodule ℂ (Space L H)}
    {n : ℕ} {t : Twist}

open Radius

def Disk (x : Cell L H) (r : ℝ) (A : EndC L H) := Supported (sites (inside x r)) 0 A

def Distant (x : Cell L H) (r : ℝ) (A : EndC L H) := ∀ B, Disk x r B → Commute A B

theorem Disk.shift (h : Disk y r A) (hh : sep x y + r ≤ R) : Disk x R A := by
  apply Supported.mono h
  apply sites_mono
  exact fun z hz => mem_filter.mpr ⟨mem_univ _,(sep_tri x y z).trans
    ((add_le_add le_rfl (show sep y z ≤ r from (mem_filter.mp hz).2)).trans hh)⟩

theorem Disk.enlarge (h : Disk x r A) (hr : r ≤ R) : Disk x R A :=
  Supported.mono h (sites_mono (inside_mono hr x))

theorem Disk.far (h : Disk y r A) (hh : R+r < sep x y) : Distant x R A :=
  fun _ hb => (Supported.commute hb h (sites_disjoint (disjoint_inside hh))).symm

theorem Disk.bracket_mem (ha : Disk x r A) (hb : Disk x r B) : Disk x r (Resolution.bracket A B) := by
  have hx := Supported.mul ha hb
  have hy := Supported.mul hb ha
  simpa only [Disk,Resolution.bracket,zero_add] using (hx.sub hy)

theorem Distant.bracket_bound (h : Distant x R D) (A : EndC L H) :
    ‖Resolution.bracket D A‖ ≤ 2*‖D‖*error (Supported.space (sites (inside x R)) 0) A := by
  obtain ⟨B,hb,he⟩ := nearest (Supported.space (sites (inside x R)) 0) A
  have hh := bracket_norm D (A-B)
  rw [bracket_right,show Resolution.bracket D B = 0 from sub_eq_zero.mpr (h _ hb).eq,sub_zero] at hh
  rwa [he]

structure Reach (K : EndC L H) (δ R ε : ℝ) (n : ℕ) : Prop where
  gap : 0 < δ
  radius : 0 ≤ R
  err : 0 ≤ ε
  self : star K = K
  localize : ∀ {x : Cell L H} {A : EndC L H}, Disk x (R/16) A →
    ∀ s : ℝ, |s| ≤ n*duration δ →
      error (Supported.space (sites (inside x R)) 0) (Flow.orbit K A s) ≤ ε*‖A‖

theorem reach_of_budget {hr : 0 < r} (h : Distributed (Scale.linear L H hr) M K)
    (hm : 0 ≤ M) (hk : star K = K) (hd : 0 < δ) (hR : 0 ≤ R) (he : 0 ≤ ε)
    (hw : exp (4*r*(R/16))*volumeSum (r/2)*
      exp ((Radius.speed (volumeSum (r/2)) M+1)*(n*duration δ)-(r/2)*R) ≤ ε) :
    Reach K δ R ε n := by
  refine ⟨hd,hR,he,hk,?_⟩
  intro x A ha s hs
  have ht := Series.atom (d := Scale.linear L H hr) (x := x) (R := R/16) (by positivity) ha
  have hv := volumeSum_pos (r/2)
  refine (h.orbit_error hm hk ht s R).trans ?_
  have hi := mul_le_mul_of_nonneg_left hs (velocity_pos (volumeSum (r/2)) hm).le
  refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (sub_le_sub hi le_rfl))
    (by positivity)).trans ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hw (norm_nonneg A))
end

section
variable {L H : ℕ} [NeZero L] [NeZero H] {r R ρ δ η m b M ε : ℝ}
    {A B C D K J U : EndC L H} {x y : Cell L H} {V : Submodule ℂ (Space L H)}
    {n : ℕ} {t : Twist}

open Radius

namespace Reach

variable (h : Reach K δ R ε n)
include h

theorem approximate (ha : Disk x (R/16) A) :
    ∃ B, Disk x R B ∧ ‖driver K δ A n - B‖ ≤ ε*‖A‖*(n*duration δ) := by
  let S := Supported.space (sites (inside x R)) 0
  obtain ⟨B,hb,he⟩ := nearest S (driver K δ A n)
  refine ⟨B,hb,?_⟩
  rw [← he]
  exact driver_error_subspace S h.gap n (mul_nonneg h.err (norm_nonneg A))
    (fun s hs => h.localize ha _ (by rw [abs_of_nonneg hs.1]; exact hs.2))

theorem change (ha : Disk x (R/16) A) (hj : star J = J) (hd : Distant x R (K-J)) :
    ‖driver K δ A n - driver J δ A n‖ ≤ 2*‖K-J‖*(ε*‖A‖)*(n*duration δ)^2 := by
  have he := h.err
  refine driver_duhamel hj h.gap n (by positivity) ?_
  intro s hs
  exact (hd.bracket_bound _).trans (mul_le_mul_of_nonneg_left
    (h.localize ha s (by rw [abs_of_nonneg hs.1]; exact hs.2)) (by positivity))

theorem far (ha : Disk x (R/16) A) (hd : Distant x R D) :
    ‖Resolution.bracket A (driver K δ D n)‖ ≤ 2*‖D‖*(ε*‖A‖)*(n*duration δ) := by
  have he := h.err
  refine driver_reverse h.self h.gap n (by positivity) ?_
  intro s hs
  exact (hd.bracket_bound _).trans (mul_le_mul_of_nonneg_left
    (h.localize ha s hs) (by positivity))

end Reach
end

end Response

end FCI.Bose.Spin
