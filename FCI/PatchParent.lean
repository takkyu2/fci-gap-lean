module

public import FCI.PatchGround
public import FCI.PatchEnergy

/-!
# Replacing a square-torus patch costs only boundary energy and missing charge
-/

@[expose] public section
noncomputable section
open Real Finset
open scoped Fin.CommRing
namespace FCI.Box.Patch
open _root_.FCI.Frame Cooling Fock Screen Harmonic


variable {L H D n N J : ℕ} [NeZero L] [NeZero H] [NeZero D]
    {hL : L ≤ D} {hH : H ≤ D} {v : Space L H} {w : Space D D} {s t : Twist}
    {μ c C : ℝ} {p : Pulse (Space L H)} {b : Pulse (Space D D)}
    (a : Fibres (orb (embed hL hH)))

theorem Change.full (q : Change (orb (embed hL hH))) (r : HopRate) (t s : Twist)
    (μ : ℝ) (N J : ℕ) :
    |q.φ (boundedOp (parent D D t μ J)) - q.φ (a.includeOp (boundedOp (parent L H s μ N)))| ≤
      4*(r.C/r.r)*(L+(H:ℝ)) := by
  have h (m : ℕ) : q.φ ((m:ℂ) • (1 : EndC D D)) = 0 := by
    have hx := map_smul q.φ (m:ℝ) (1 : EndC D D)
    rw [q.zero,smul_zero] at hx
    rw [← Complex.ofReal_natCast]
    exact (congrArg q.φ (Complex.coe_smul (m:ℝ) (1 : EndC D D))).trans hx
  rw [expansion,expansion,map_sub a.includeOp,map_add a.includeOp,map_smul a.includeOp,
    map_sub a.includeOp,map_smul a.includeOp,map_one]
  have he (X : EndC D D) : q.φ ((μ:ℂ) • X) = μ*q.φ X := by
    have hx := map_smul q.φ μ X
    exact (congrArg q.φ (Complex.coe_smul μ X)).trans hx
  simp only [map_sub,map_add,he,h,q.density a,q.number a,sub_sub_sub_cancel_right,
    add_sub_add_right_eq_sub]
  exact q.kinetic a r t s

theorem parent_cost (r : HopRate) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hg : v ∈ ground L H s n) (hk : w ∈ ground D D t J)
    (hp : Cooled p s N μ c C) (hc : 1 ≤ c) (hC : 0 < C) :
    averageValue (a.replace v w) (boundedOp (parent D D t μ J)) ≤
      μ*(N-(n:ℝ)) + 4*(r.C/r.r)*(L+(H:ℝ)) := by
  have he := (abs_le.mp ((changeOf a hv hw).full a r t s μ N J)).2
  have hi (X) : averageValue (a.replace v w) (a.includeOp X) = Cooling.val X v := a.inside_value X v hw
  rw [change_value,change_value,hi,
    chemical hg hv,chemical hk hw,sub_self,mul_zero,sub_zero] at he
  have hn := included_nn a (boundedOp (parent L H s μ N)) (fun x =>
    nonneg_of_mul_nonneg_right
      ((mul_nonneg (zero_le_one.trans hc) (aux_nn s x)).trans (hp.detectors x)) hC) w
  linarith only [he,hn]

end FCI.Box.Patch
