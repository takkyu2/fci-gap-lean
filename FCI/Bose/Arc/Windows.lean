module

public import FCI.Bose.Arc.Weighted

/-!
# Uniform families and distance from the boundary of a protected disk
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical.Arc

open Box Matrix

class Windows (Ω : Type) where
  nx : Ω → ℕ
  ny : Ω → ℕ
  xpos : ∀ u, NeZero (nx u)
  ypos : ∀ u, NeZero (ny u)
  center : ∀ u, Cell (nx u) (ny u)
  width : Ω → ℝ
  speed : Ω → ℝ
  speed_nn : ∀ u, 0 ≤ speed u

attribute [instance] Windows.xpos Windows.ypos

open Windows
variable {Ω : Type} [Windows Ω] {v w : Ω → ℝ} {s r C B : ℝ} {a b : Bool}

abbrev Pix (u : Ω) := Cell (nx u) (ny u)
abbrev Ix (u : Ω) := Index (nx u) (ny u)
abbrev ArrayM (Ω : Type) [Windows Ω] := ∀ u : Ω, Mono (nx u) (ny u)

def depth (u : Ω) (x : Pix u) := max (width u - sep (center u) x) 0

theorem depth_nn (u : Ω) (x : Pix u) : 0 ≤ depth u x := le_max_right ..

theorem depth_le (u : Ω) (x y : Pix u) : depth u x ≤ sep x y + depth u y := by
  have h := le_max_left (width u - sep (center u) y) 0
  refine max_le ?_ (add_nonneg (sep_nn x y) (depth_nn u y))
  unfold depth
  linarith only [h,sep_tri (center u) x y]

def reach (b : Bool) (u : Ω) (x y : Pix u) :=
  if b then max (sep x y) (max (depth u x) (depth u y)) else sep x y

theorem reach_symm (b : Bool) (u : Ω) (x y : Pix u) :
    reach b u x y = reach b u y x := by
  rw [reach,reach,sep_symm,max_comm (depth u x)]

theorem reach_ge (b : Bool) (u : Ω) (x y : Pix u) : sep x y ≤ reach b u x y := by
  cases b
  · exact le_rfl
  · exact le_max_left ..

theorem reach_nn (b : Bool) (u : Ω) (x y : Pix u) : 0 ≤ reach b u x y :=
  (sep_nn ..).trans (reach_ge ..)

theorem reach_first (u : Ω) (x y : Pix u) : depth u x ≤ reach true u x y :=
  (le_max_left ..).trans (le_max_right ..)

theorem reach_second (u : Ω) (x y : Pix u) : depth u y ≤ reach true u x y := by
  rw [reach_symm]; exact reach_first ..

theorem reach_add (a b : Bool) (u : Ω) (x y z : Pix u) :
    reach (a || b) u x z ≤ reach a u x y + reach b u y z := by
  have h := (sep_tri x y z).trans (add_le_add (reach_ge a u x y) (reach_ge b u y z))
  cases a
  · cases b
    · exact h
    · refine max_le h (max_le ((depth_le u x y).trans
        (add_le_add (reach_ge ..) (reach_first ..))) ?_)
      exact (reach_second ..).trans (le_add_of_nonneg_left (reach_nn ..))
  · refine max_le h (max_le ((reach_first ..).trans (le_add_of_nonneg_right
      (reach_nn ..))) ?_)
    have e := depth_le u z y
    rw [sep_symm,add_comm] at e
    exact e.trans (add_le_add (reach_second ..) (reach_ge ..))

variable {A T : ArrayM Ω}

def Spread (b : Bool) (w : Ω → ℝ) (r C : ℝ) (A : ArrayM Ω) :=
  ∀ (u : Ω) (i j : Ix u), ‖A u i j‖ ≤ C * w u * exp (-r * reach b u i.1 j.1)

theorem Spread.fast (h : Spread b w r C A) (hr : 0 ≤ r) (hc : 0 ≤ C)
    (hw : ∀ u, 0 ≤ w u) (u : Ω) : Fast r (C*w u) (A u) := by
  intro i j
  exact (h u i j).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonpos_left (reach_ge ..) (neg_nonpos.mpr hr)))
    (mul_nonneg hc (hw u)))

theorem Spread.mono (h : Spread b w r C A) (hs : s ≤ r)
    (hc : 0 ≤ C) (hw : ∀ u, 0 ≤ w u) : Spread b w s C A := by
  intro u i j
  exact (h u i j).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hs) (reach_nn ..)))
    (mul_nonneg hc (hw u)))

theorem Spread.adj (h : Spread b w r C A) :
    Spread b w r C (fun u => (A u)ᴴ) := by
  intro u i j
  dsimp only
  rw [conjTranspose_apply,norm_star,reach_symm]; exact h u j i

theorem Spread.prod (h : Spread a v r C A) (g : Spread b w r B T)
    (hr : 0 < r) (hc : 0 ≤ C) (hb : 0 ≤ B)
    (hv : ∀ u, 0 ≤ v u) (hw : ∀ u, 0 ≤ w u) :
    Spread (a || b) (v*w) (r/2) (C*B*rowSum (r/2) 1) (A*T) := by
  intro u i j
  have hp := half_pos hr
  have hs : ∑ k : Ix u, decay (r/2) i.1 k.1 ≤ rowSum (r/2) 1 := by
    rw [Fintype.sum_prod_type]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,← mul_sum,
      rowSum,one_mul]
    exact mul_le_mul_of_nonneg_left (decay_sum hp _) (by norm_num)
  have hu := hv u
  have ht := hw u
  rw [Pi.mul_apply,Pi.mul_apply,Matrix.mul_apply]
  refine (norm_sum_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (mul_nonneg hc hb))
      (mul_nonneg hu ht)) (exp_pos _).le))
  rw [mul_sum,sum_mul,sum_mul]
  refine sum_le_sum fun k _ => ?_
  rw [norm_mul]
  refine (mul_le_mul (h u i k) (g u k j) (norm_nonneg _) (by positivity)).trans ?_
  have hx : exp (-r*reach a u i.1 k.1) * exp (-r*reach b u k.1 j.1) ≤
      decay (r/2) i.1 k.1 * exp (-(r/2)*reach (a || b) u i.1 j.1) := by
    rw [decay,← exp_add,← exp_add,exp_le_exp]
    have h₁ := reach_add a b u i.1 k.1 j.1
    have h₂ := reach_ge a u i.1 k.1
    have h₃ := reach_nn b u k.1 j.1
    nlinarith only [mul_le_mul_of_nonneg_left h₁ hr.le,mul_le_mul_of_nonneg_left h₂ hr.le,
      mul_nonneg hr.le h₃]
  convert mul_le_mul_of_nonneg_left hx (show 0 ≤ C*v u*(B*w u) by positivity)
    using 1 <;> ring

end FCI.Bose.Canonical.Arc
