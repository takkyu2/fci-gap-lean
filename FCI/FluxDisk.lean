module

public import FCI.DriverReverse
public import FCI.NarrowProjection
public import FCI.ProbeCut

/-!
# Local neutral disks and finite-time propagation bounds
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
namespace FCI.Box
open Cooling Fock Screen Flow Flow.Resolution
namespace Flux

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

theorem Disk.bracket_mem (ha : Disk x r A) (hb : Disk x r B) : Disk x r (bracket A B) := by
  have hx := Supported.mul ha hb
  have hy := Supported.mul hb ha
  simpa only [Disk,bracket,zero_add] using (hx.sub hy)

theorem Distant.bracket_bound (h : Distant x R D) (A : EndC L H) :
    ‖bracket D A‖ ≤ 2*‖D‖*error (Supported.space (sites (inside x R)) 0) A := by
  obtain ⟨B,hb,he⟩ := nearest (Supported.space (sites (inside x R)) 0) A
  have hh := bracket_norm D (A-B)
  rw [bracket_right,show bracket D B = 0 from sub_eq_zero.mpr (h _ hb).eq,sub_zero] at hh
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

end Flux
end FCI.Box
