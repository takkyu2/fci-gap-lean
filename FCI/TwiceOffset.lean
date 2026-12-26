module

public import FCI.TwiceTail

/-!
# Grouping the variational loss by displacement
-/

@[expose] public section
noncomputable section
open Finset Real
open scoped InnerProductSpace
namespace FCI.Box
open Fock Cooling Signal

variable {L H : ℕ} [NeZero L] [NeZero H] {V W : Submodule ℂ (Space L H)}
  {ν l R δ : ℝ} {s : Finset (Cell L H)} {X : Cell L H → EndC L H} {v : Space L H}

def Spaced (s : Finset (Cell L H)) (R : ℝ) :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → R < rootDist x y

theorem rootOffset (x z : Cell L H) : rootDist x (x+z) = rootDist 0 z := by
  unfold rootDist
  simp only [add_comm x z,sep,add_sub_cancel_right,sub_zero]

theorem offset_sum (s : Finset (Cell L H)) (f : Cell L H → Cell L H → ℝ) :
    ∑ x ∈ s, ∑ y ∈ s, f x y =
      ∑ z, ∑ x ∈ s.filter (fun x => x+z ∈ s), f x (x+z) := by
  simp only [Finset.sum_filter]
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun x _ => ?_
  conv_lhs => rw [← show univ.filter (fun y => y ∈ s) = s by ext; simp, Finset.sum_filter]
  exact (Fintype.sum_equiv (Equiv.addLeft x) _ _ fun _ => rfl).symm

omit [NeZero L] [NeZero H] in
theorem twice_diag {A : EndC L H} (h : star A = A) :
    twice A (tangent A δ v) = 0 := by
  have he : A * tangent A δ v = tangent A δ v * A := by
    simp only [tangent,star_mul,h,mul_sub,sub_mul,smul_mul_assoc,mul_assoc]
    ext v : 1
    simp only [sub_apply,mul_apply_eq_comp,smul_apply,map_smul]
  rw [twice,he,sub_self,mul_zero,zero_mul,sub_self]

theorem twice_offsets (s : Finset (Cell L H)) (X : Cell L H → EndC L H)
    (δ : ℝ) (v : Space L H) :
    (∑ x ∈ s, Cooling.val (twice (X x) (Signal.slope X s δ v)) v) =
      ∑ z, ∑ x ∈ s.filter (fun x => x+z ∈ s),
        Cooling.val (twice (X x) (tangent (X (x+z)) δ v)) v := by
  rw [← offset_sum s (fun x y => Cooling.val (twice (X x) (tangent (X y) δ v)) v)]
  simp only [Signal.slope,twice,mul_sum,sum_mul,← sum_sub_distrib,Cooling.val,sum_apply,
    inner_sum,Complex.re_sum]

theorem twice_scale (hν : 0 < ν) (hl : 1 ≤ l) (hR : 4*l ≤ R) {d : ℝ}
    (hd : R < d) (q : ℕ) :
    1080*attenuation ν (clearance l d)*(l+2*d)^q ≤
      1080*3^q*attenuation (ν/8) R * (d^q*attenuation (ν/8) d) := by
  have ha : attenuation ν (clearance l d) ≤ attenuation (ν/8) R * attenuation (ν/8) d := by
    rw [← attenuation_add, attenuation,attenuation,exp_le_exp]
    have he : (R+d)/8 ≤ clearance l d := le_max_of_le_right (by linarith)
    linarith only [mul_le_mul_of_nonneg_left he hν.le]
  have hb : 0 ≤ d := by linarith
  have hc := pow_le_pow_left₀ (show 0 ≤ l+2*d by positivity) (show l+2*d ≤ 3*d by linarith) q
  refine (mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 1080)) hc
    (by positivity) (mul_nonneg (by norm_num) (mul_nonneg (attenuation_pos ..).le
      (attenuation_pos ..).le))).trans_eq ?_
  rw [mul_pow]
  ring

theorem Detects.offset (h : Detects V W ν l 1 s X) (hs : Spaced s R)
    (hν : 0 < ν) (hl : 1 ≤ l) (hR : 4*l ≤ R)
    (hd : δ ∈ Set.Icc (0:ℝ) 1) (hw : v ∈ W) (hn : ‖v‖ = 1) (q : ℕ) (z : Cell L H) :
    (∑ x ∈ s.filter (fun x => x+z ∈ s),
        Cooling.val (twice (X x) (tangent (X (x+z)) δ v)) v) ≤
      1080*3^q*attenuation (ν/8) R * ((rootDist 0 z)^q*attenuation (ν/8) (rootDist 0 z)) *
        demand V W ν q := by
  let F := s.filter fun x => x+z ∈ s
  let d := rootDist 0 z
  have hp := (demand_bounds V W ν q).1
  have hz := rootDist_nn 0 z
  have hr := attenuation_pos (ν/8) R
  have hg := attenuation_pos (ν/8) (rootDist 0 z)
  by_cases ht : ∃ x ∈ F, x ≠ x+z
  · obtain ⟨a,ha,hne⟩ := ht
    obtain ⟨hi,hj⟩ := mem_filter.mp ha
    have hm : R < d := by simpa only [rootOffset] using hs a hi _ hj hne
    have he : Detects V W ν (l+2*d) (1080*attenuation ν (clearance l d)) F
        (fun x => twice (X x) (tangent (X (x+z)) δ v)) := by
      intro x hx
      obtain ⟨hi,hj⟩ := mem_filter.mp hx
      simpa only [rootOffset] using (h x hi).twice ((h _ hj).tangent hd hn)
    have hk := attenuation_pos ν (clearance l d)
    exact (he.sum (by unfold d; linarith) (by positivity) hw hn q).trans
      (mul_le_mul_of_nonneg_right (twice_scale hν hl hR hm q) hp)
  · rw [sum_eq_zero]
    · positivity
    · intro x hx
      have hne : x = x+z := by_contradiction fun he => ht ⟨x,hx,he⟩
      rw [← hne,twice_diag (h _ (mem_filter.mp hx).1).symm]
      simp [Cooling.val]

def diagonalCost (ν : ℝ) (q : ℕ) := 1080*3^q*rootVolume (ν/8) q

theorem Detects.curvature (h : Detects V W ν l 1 s X) (hs : Spaced s R)
    (hν : 0 < ν) (hl : 1 ≤ l) (hR : 4*l ≤ R)
    (hd : δ ∈ Set.Icc (0:ℝ) 1) (hw : v ∈ W) (hn : ‖v‖ = 1) (q : ℕ) :
    (∑ x ∈ s, Cooling.val (twice (X x) (Signal.slope X s δ v)) v) ≤
      diagonalCost ν q * attenuation (ν/8) R * demand V W ν q := by
  rw [twice_offsets]
  refine (sum_le_sum (fun z _ => h.offset hs hν hl hR hd hw hn q z)).trans ?_
  rw [← sum_mul,← mul_sum]
  have hr := attenuation_pos (ν/8) R
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (rootVolume_sum (show 0 < ν/8 by positivity) q (0:Cell L H)) (by positivity))
      (demand_bounds V W ν q).1).trans_eq ?_
  unfold diagonalCost
  ring

end FCI.Box
