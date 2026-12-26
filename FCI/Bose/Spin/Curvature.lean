module

public import FCI.Bose.Spin.Indicators
public import FCI.SignalSelection

/-!
# A variational curvature bound with a square-root tail
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Box Fock Screen Cooling Signal

section
variable {L H : ℕ} [NeZero L] [NeZero H] {x y : Cell L H}
    {l ν M N : ℝ} {d : ℤ} {A B : EndC L H}

theorem SqrtTail.commutator_norm (h : SqrtTail x 0 ν l M A) (k : SqrtTail y d ν l N B) :
    ‖A*B-B*A‖ ≤ 6*M*N*attenuation ν (clearance l (rootDist x y)) := by
  have hm := h.nn
  have hn := k.nn
  by_cases he : rootDist x y/2 ≤ l
  · rw [clearance,max_eq_left (sub_nonpos.mpr he),attenuation,mul_zero,Real.exp_zero,mul_one]
    refine (norm_sub_le ..).trans ((add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul h.norm k.norm (norm_nonneg _) hm))
      ((norm_mul_le _ _).trans (mul_le_mul k.norm h.norm (norm_nonneg _) hn))).trans ?_)
    linarith only [mul_nonneg hm hn]
  have hp := (not_le.mp he).le
  obtain ⟨X,hx,h₁,ha⟩ := h.bounded hp
  obtain ⟨Y,hy,hb⟩ := k.approx _ hp
  have hd := sites_disjoint (separate_ball (show 0 < rootDist x y by linarith [h.one]))
  have hc := hx.commute hy hd
  rw [clearance,max_eq_right (sub_nonneg.mpr hp)]
  have hq := mul_nonneg hm (attenuation_pos ν (rootDist x y/2-l)).le
  have hr := mul_nonneg hn (attenuation_pos ν (rootDist x y/2-l)).le
  have hh : A*B-B*A = (A-X)*B + X*(B-Y) - (B*(A-X)+(B-Y)*X) := by
    rw [sub_mul,mul_sub,mul_sub,sub_mul,hc.eq]
    abel
  rw [hh]
  refine (norm_sub_le ..).trans ((add_le_add
    ((norm_add_le ..).trans (add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul ha k.norm (norm_nonneg _) hq))
      ((norm_mul_le _ _).trans (mul_le_mul h₁ hb (norm_nonneg _) (by positivity)))))
    ((norm_add_le ..).trans (add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul k.norm ha (norm_nonneg _) hn))
      ((norm_mul_le _ _).trans (mul_le_mul hb h₁ (norm_nonneg _) hr))))).trans_eq ?_)
  ring

theorem SqrtTail.commutator (h : SqrtTail x 0 ν l M A) (k : SqrtTail y d ν 1 N B) :
    SqrtTail x d ν (l+2*rootDist x y)
      (6*M*N*attenuation ν (clearance l (rootDist x y))) (A*B-B*A) := by
  have k' := k.mono h.one le_rfl
  have h' := h.mono (le_add_of_nonneg_right (rootDist_nn x y)) le_rfl
  have h₁ := h'.mul (k'.move x)
  have h₂ := (k'.move x).mul h'
  rw [zero_add] at h₁
  rw [add_zero] at h₂
  have hh := h₁.sub h₂
  rw [show 3*M*N+3*N*M = 6*M*N by ring] at hh
  exact (hh.spend (clearance_nn ..) (h.commutator_norm k')).mono
    (by linarith [clearance_le h.one (rootDist_nn x y)]) le_rfl
end

section
variable {L H : ℕ} [NeZero L] [NeZero H] {V W : Submodule ℂ (Space L H)}
  {ν l M δ : ℝ} {x y : Cell L H} {A B : EndC L H} {v : Space L H}

theorem Detector.tangent (h : Detector V W x ν l 1 A)
    (hd : δ ∈ Set.Icc (0:ℝ) 1) (hn : ‖v‖ = 1) :
    Detector V W x ν l 30 (Signal.tangent A δ v) := by
  have hh : ‖A v‖ ≤ 1 := (A.le_opNorm _).trans (by rw [hn,mul_one]; exact h.tail.norm)
  have hk : |δ*(1-‖A v‖^2)| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg hd.1 (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) hh)))]
    exact (mul_le_of_le_one_right hd.1 (sub_le_self _ (sq_nonneg _))).trans hd.2
  rw [Signal.tangent,star_mul,h.symm]
  apply (h.square.square.sub (h.square.scale _)).mono le_rfl
  linarith only [hk]

theorem SqrtTail.comm_same (h : SqrtTail x 0 ν l 1 A) (k : SqrtTail y 0 ν l M B) :
    SqrtTail x 0 ν (l+2*rootDist x y)
      (6*M*attenuation ν (clearance l (rootDist x y))) (A*B-B*A) := by
  have h' := h.mono (le_add_of_nonneg_right (rootDist_nn x y)) le_rfl
  have hu := (h'.mul (k.move x)).sub ((k.move x).mul h')
  rw [zero_add,show 3*1*M+3*M*1 = 6*M by ring] at hu
  have he := h.commutator_norm k
  rw [mul_one] at he
  exact (hu.spend (clearance_nn ..) he).mono
    (by linarith [clearance_le h.one (rootDist_nn x y)]) le_rfl

theorem Detector.twice (h : Detector V W x ν l 1 A) (k : Detector V W y ν l 30 B) :
    Detector V W x ν (l+2*rootDist x y)
      (1080*attenuation ν (clearance l (rootDist x y))) (Signal.twice A B) := by
  have ha := h.toPreserves
  have hb := k.toPreserves
  have hc := (ha.mul hb).sub (hb.mul ha)
  refine ⟨(ha.mul hc).sub (hc.mul ha),?_,?_⟩
  · rw [Signal.twice,star_sub (A*(A*B-B*A)) ((A*B-B*A)*A),star_mul,star_mul,
      star_sub (A*B) (B*A),star_mul,star_mul,h.symm,k.symm]
    simp only [mul_sub,sub_mul]
    abel
  · have hf := h.tail.comm_same k.tail
    have he := h.tail.mono (le_add_of_nonneg_right
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (rootDist_nn x y))) le_rfl
    have hh := (he.mul hf).sub (hf.mul he)
    rw [zero_add] at hh
    exact hh.mono le_rfl (le_of_eq (by ring))
end

section
variable {L H : ℕ} [NeZero L] [NeZero H] {V W : Submodule ℂ (Space L H)}
  {ν l R δ : ℝ} {s : Finset (Cell L H)} {X : Cell L H → EndC L H} {v : Space L H}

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
end

end FCI.Bose.Spin
