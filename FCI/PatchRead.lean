module

public import FCI.PatchBudget
public import FCI.SignalSelection

/-!
# Local test separating a defect state from a reference state
-/

@[expose] public section
noncomputable section
open Real Finset
open scoped Fin.CommRing
namespace FCI.Box.Patch
open _root_.FCI.Frame Cooling Fock Screen Harmonic


open scoped InnerProductSpace
variable {L H D : ℕ} [NeZero L] [NeZero H] [NeZero D]
    {hL : L ≤ D} {hH : H ≤ D} {v u : Space L H} {w : Space D D}
    {V W : Submodule ℂ (Space L H)} {x : Cell L H}
    {r l δ z R : ℝ} {X : EndC L H}

theorem range_choice (hr : 0 < r) (hd : 0 < δ) :
    ∃ C ≥ (1:ℝ), ∀ l ≥ (1:ℝ), 3*attenuation r (C*l-l) ≤ δ/16 := by
  obtain ⟨a,ha⟩ := Filter.eventually_atTop.mp (Mesh.poly_exp (48/δ) 0 hr)
  let C := max a 0 + 1
  refine ⟨C,by unfold C; grind,fun l hl => ?_⟩
  have hb : a ≤ C*l-l := by
    unfold C
    linarith only [le_mul_of_one_le_right (le_max_right a (0:ℝ)) hl,le_max_left a (0:ℝ)]
  have he := ha _ hb
  rw [pow_zero,mul_one] at he
  rw [attenuation,neg_mul,exp_neg]
  field_simp at he ⊢
  linarith only [he]

structure LocalTest (x : Cell L H) (z : ℝ) (Y : EndC L H) : Prop where
  supp : Supported (sites (inside x (z^2))) 0 Y
  norm : ‖Y‖ ≤ 12
  symm : star Y = Y

theorem test_diff (h : Detector V W x r l 1 X)
    (hv : ‖v‖ = 1) (hu : ‖u‖ = 1) (hg : u ∈ V) (hit : δ/4 ≤ ‖X v‖^2)
    (hz : l ≤ z) (he : 3*attenuation r (z-l) ≤ δ/16) :
    ∃ Y : EndC L H, LocalTest x z Y ∧ δ/4 ≤ Cooling.val Y v - Cooling.val Y u := by
  obtain ⟨Y,hy,hn,hb⟩ := h.tail.square.bounded hz
  simp only [mul_one] at hb hn
  have hk (a : Space L H) (ha : ‖a‖ = 1) :
      |‖X a‖^2 - Cooling.val Y a| ≤ δ/16 := by
    have hf := val_bound (star X*X-Y) a
    rw [val_sub,square_val,ha,one_pow,mul_one] at hf
    exact hf.trans (hb.trans he)
  have hs (a : Space L H) : Cooling.val (star Y) a = Cooling.val Y a := by
    rw [Cooling.val,Cooling.val,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right,← inner_conj_symm a (Y a),Complex.conj_re]
  refine ⟨Y+star Y,⟨hy.add hy.adj,?_,by rw [star_add Y (star Y),star_star,add_comm]⟩,?_⟩
  · refine (norm_add_le ..).trans ?_
    rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint.norm_map]
    linarith
  · have hc := hk u hu
    rw [h.kills u hg,norm_zero] at hc
    rw [val_add,val_add,hs,hs]
    linarith only [hit,(abs_le.mp hc).1,(abs_le.mp (hk v hv)).2]

end FCI.Box.Patch
