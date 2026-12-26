module

public import FCI.Bose.Spin.PatchForm
public import FCI.Bose.Spin.Cooled

/-!
# Uniform perimeter cost of implanting a state, with unrelated twists
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin.Patch
open Box _root_.FCI.Frame Cooling Fock Screen Harmonic Box.Patch
open scoped Fin.CommRing

section
variable {L H D n N : ℕ} [NeZero L] [NeZero H] [NeZero D]
    {f : Cell L H ↪ Cell D D} {v : Space L H} {s : Twist}

theorem chemical (hg : v ∈ ground L H s n) (hv : ‖v‖ = 1) (μ : ℝ) (N : ℕ) :
    Cooling.val (boundedOp (hard L H s μ N)) v = μ*(N-(n:ℝ)) := by
  have hm : Bose.Dark s n v := hg
  have hz := (kinetic_zero s v).mpr ((Bose.kernel s v).mpr hm.low)
  change energy (hard L H s μ N) v = _
  rw [hard,spin_energy,hz,zero_add,← mul_sub,← Box.signed,signed_sector N hm.sector,hv,
    one_pow,mul_one]

omit [NeZero L] [NeZero H] [NeZero D] in
theorem included_nn (a : Fibres (orb f)) (A : EndC L H) (ha : ∀ v, 0 ≤ Cooling.val A v)
    (w : Space D D) : 0 ≤ Cooling.val (a.includeOp A) w := by
  rw [Cooling.val,← a.inner w (a.includeOp A w),Complex.re_sum]
  refine sum_nonneg fun j _ => ?_
  rw [a.read_include]
  exact ha _
end

section
namespace Change

variable {L H D : ℕ} [NeZero L] [NeZero H] [NeZero D] {hL : L ≤ D} {hH : H ≤ D}
    (q : Change (orb (embed hL hH))) (a : Fibres (orb (embed hL hH)))

theorem four (F G : Fin 2 → Fin 2 → ℝ) (b c : ℝ) (h : ∀ i j, |F i j - G i j| ≤ b*c) :
    |(∑ i, ∑ j, F i j) - ∑ i, ∑ j, G i j| ≤ 4*b*c := by
  simp only [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun i _ =>
    (abs_sum_le_sum_abs ..).trans (sum_le_sum (fun j _ => h i j)))).trans_eq ?_)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  ring

theorem kinetic (p : Short.Rate) (t s : Twist) :
    |q.φ (boundedOp (Bose.hop (kin D D t))) -
      q.φ (a.includeOp (boundedOp (Bose.hop (kin L H s))))| ≤ 4*(p.C/p.r)*(L+(H:ℝ)) := by
  let f := orb (embed hL hH)
  let F := fun x y => q.both (f x) y (kin D D t (f x) y)
  let G := fun x y => q.pick (f x) (f y) (kin L H s x y)
  rw [q.outer (kin_hermitian t),q.inner a]
  change |(∑ x, ∑ y, F x y) - (∑ x, ∑ y, G x y)| ≤ _
  rw [reorder F,reorder G]
  have hb (i j : Fin 2) :
      |(∑ x, ∑ y, F (x,i) (y,j)) - ∑ x, ∑ y, G (x,i) (y,j)| ≤
        p.C/p.r*(L+(H:ℝ)) :=
    comparison (hL := hL) (hH := hH)
      (u := fun x y => q.both (f (x,i)) (y,j))
      (v := fun x y => q.pick (f (x,i)) (f (y,j))) t s p i j
      (fun _ _ _ => q.both_bound ..) (fun _ _ _ => q.pick_bound ..)
      (fun x y => q.both_in (x,i) (y,j))
  exact four _ _ _ _ hb

end Change
end

section
variable {L H D n N J : ℕ} [NeZero L] [NeZero H] [NeZero D]
    {hL : L ≤ D} {hH : H ≤ D} {v : Space L H} {w : Space D D} {s t : Twist}
    {μ c C : ℝ} {p : Station L H} {b : Station D D}
    (a : Fibres (orb (embed hL hH)))

theorem Change.full (q : Change (orb (embed hL hH))) (r : Short.Rate) (t s : Twist)
    (μ : ℝ) (N J : ℕ) :
    |q.φ (boundedOp (hard D D t μ J)) - q.φ (a.includeOp (boundedOp (hard L H s μ N)))| ≤
      4*(r.C/r.r)*(L+(H:ℝ)) := by
  have h (m : ℕ) : q.φ ((m:ℂ) • (1 : EndC D D)) = 0 := by
    have hx := map_smul q.φ (m:ℝ) (1 : EndC D D)
    rw [q.zero,smul_zero] at hx
    rw [← Complex.ofReal_natCast]
    exact (congrArg q.φ (Complex.coe_smul (m:ℝ) (1 : EndC D D))).trans hx
  rw [expansion,expansion,map_sub a.includeOp,map_smul a.includeOp,
    map_sub a.includeOp,map_smul a.includeOp,map_one]
  have he (X : EndC D D) : q.φ ((μ:ℂ) • X) = μ*q.φ X := by
    have hx := map_smul q.φ μ X
    exact (congrArg q.φ (Complex.coe_smul μ X)).trans hx
  simp only [map_sub,he,h,q.number a,sub_sub_sub_cancel_right]
  exact q.kinetic a r t s

theorem parent_cost (r : Short.Rate) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hg : v ∈ ground L H s n) (hk : w ∈ ground D D t J)
    (hp : Cooled p s N μ c C) :
    averageValue (a.replace v w) (boundedOp (hard D D t μ J)) ≤
      μ*(N-(n:ℝ)) + 4*(r.C/r.r)*(L+(H:ℝ)) := by
  have he := (abs_le.mp ((changeOf a hv hw).full a r t s μ N J)).2
  have hi (X) : averageValue (a.replace v w) (a.includeOp X) = Cooling.val X v := a.inside_value X v hw
  rw [change_value,change_value,hi,
    chemical hg hv,chemical hk hw,sub_self,mul_zero,sub_zero] at he
  have hn := included_nn a (boundedOp (hard L H s μ N)) hp.nn w
  linarith only [he,hn]
end

end FCI.Bose.Spin.Patch
