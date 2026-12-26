module

public import FCI.Bose.Relax.LocalMixing
public import FCI.Absorption

/-!
# Local expansions and commutator decay on capped sites
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Relax
open Box Screen Cooling

section
variable {L H : ℕ} [NeZero L] [NeZero H]

structure SqrtTail (x : Cell L H) (d : ℤ) (ν l B : ℝ) (A : Action L H) : Prop where
  pos : 0 < ν
  one : 1 ≤ l
  norm : ‖A‖ ≤ B
  approx : ∀ z ≥ l, ∃ Y : Action L H, Supported (sites (inside x (z^2))) d Y ∧
    ‖A-Y‖ ≤ B * attenuation ν (z-l)

namespace SqrtTail
variable {x : Cell L H} {A B : Action L H} {ν l m M N z : ℝ} {d e : ℤ}

theorem nn (h : SqrtTail x d ν l M A) : 0 ≤ M := (norm_nonneg _).trans h.norm

theorem of_support (hν : 0 < ν) (hl : 1 ≤ l) (ha : Supported (sites (inside x (l^2))) d A)
    (hm : ‖A‖ ≤ M) : SqrtTail x d ν l M A := by
  refine ⟨hν,hl,hm,fun z hz => ⟨A,ha.mono (sites_mono
    (inside_mono (pow_le_pow_left₀ (zero_le_one.trans hl) hz _) x)),?_⟩⟩
  rw [sub_self,norm_zero]
  exact mul_nonneg ((norm_nonneg _).trans hm) (attenuation_pos ..).le

theorem mono (h : SqrtTail x d ν l M A) (hl : l ≤ m) (hm : M ≤ N) :
    SqrtTail x d ν m N A := by
  refine ⟨h.pos,h.one.trans hl,h.norm.trans hm,fun z hz => ?_⟩
  obtain ⟨Y,hy,he⟩ := h.approx _ (hl.trans hz)
  exact ⟨Y,hy,he.trans (mul_le_mul hm
    (attenuation_mono h.pos.le (by linarith)) (attenuation_pos ..).le (h.nn.trans hm))⟩

theorem bounded (h : SqrtTail x d ν l M A) (hz : l ≤ z) :
    ∃ Y : Action L H, Supported (sites (inside x (z^2))) d Y ∧
      ‖Y‖ ≤ 2*M ∧ ‖A-Y‖ ≤ M * attenuation ν (z-l) := by
  obtain ⟨Y,hy,he⟩ := h.approx z hz
  have hh := he.trans (mul_le_of_le_one_right h.nn
    (attenuation_le h.pos.le (sub_nonneg.mpr hz)))
  have hn := norm_le_norm_sub_add Y A
  rw [norm_sub_rev] at hn
  exact ⟨Y,hy,by linarith only [hh,hn,h.norm],he⟩

end SqrtTail
end

section
namespace SqrtTail

variable {L H : ℕ} [NeZero L] [NeZero H] {x : Cell L H} {A B : Action L H}
  {ν l M N : ℝ} {d e : ℤ}

theorem adj (h : SqrtTail x d ν l M A) :
    SqrtTail x (-d) ν l M (star A) := by
  have he (Y : Action L H) : ‖star Y‖ = ‖Y‖ := by
    rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint.norm_map]
  refine ⟨h.pos,h.one,(he A).le.trans h.norm,fun z hz => ?_⟩
  obtain ⟨Y,hy,hb⟩ := h.approx z hz
  exact ⟨_,hy.adj,by rw [← star_sub A Y,he]; exact hb⟩

theorem sub (h : SqrtTail x d ν l M A) (k : SqrtTail x d ν l N B) :
    SqrtTail x d ν l (M+N) (A-B) := by
  refine ⟨h.pos,h.one,(norm_sub_le _ _).trans (add_le_add h.norm k.norm),fun z hz => ?_⟩
  obtain ⟨Y,hy,hb⟩ := h.approx z hz
  obtain ⟨Z,hz,hc⟩ := k.approx z hz
  exact ⟨_,hy.sub hz,by
    rw [show A - B - (Y-Z) = A-Y-(B-Z) by abel,add_mul]
    exact (norm_sub_le _ _).trans (add_le_add hb hc)⟩

theorem smul (h : SqrtTail x d ν l M A) (a : ℂ) :
    SqrtTail x d ν l (‖a‖*M) (a • A) := by
  refine ⟨h.pos,h.one,?_,fun z hz => ?_⟩
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left h.norm (norm_nonneg _)
  · obtain ⟨Y,hy,hb⟩ := h.approx z hz
    refine ⟨_,hy.smul a,?_⟩
    rw [← smul_sub a A Y,norm_smul,mul_assoc]
    exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)

theorem mul (h : SqrtTail x d ν l M A) (k : SqrtTail x e ν l N B) :
    SqrtTail x (d+e) ν l (3*M*N) (A*B) := by
  refine ⟨h.pos,h.one,?_,fun z hz => ?_⟩
  · exact (norm_mul_le A B).trans (mul_le_mul
      (h.norm.trans (le_mul_of_one_le_left h.nn (by norm_num))) k.norm (norm_nonneg _) (by
        exact mul_nonneg (by norm_num) h.nn))
  · obtain ⟨Y,hy,hn,hb⟩ := h.bounded hz
    obtain ⟨Z,hz,hc⟩ := k.approx z hz
    refine ⟨_,hy.mul hz,?_⟩
    rw [show A*B-Y*Z = (A-Y)*B + Y*(B-Z) by rw [sub_mul,mul_sub]; abel]
    refine (norm_add_le ..).trans ((add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul hb k.norm (norm_nonneg _)
        (mul_nonneg h.nn (attenuation_pos ..).le)))
      ((norm_mul_le _ _).trans (mul_le_mul hn hc (norm_nonneg _)
        (mul_nonneg (by norm_num) h.nn)))).trans_eq ?_)
    ring

theorem square (h : SqrtTail x d ν l M A) :
    SqrtTail x 0 ν l (3*M*M) (star A*A) := by
  simpa only [neg_add_cancel] using h.adj.mul h

end SqrtTail
end

section
variable {L H : ℕ} [NeZero L] [NeZero H] {x y : Cell L H}
    {l z s ν M N : ℝ} {d : ℤ} {A : Action L H}

theorem SqrtTail.move (h : SqrtTail y d ν l M A) (x : Cell L H) :
    SqrtTail x d ν (l+rootDist x y) M A := by
  refine ⟨h.pos,le_add_of_le_of_nonneg h.one (rootDist_nn ..),h.norm,fun z hz => ?_⟩
  obtain ⟨Y,hy,he⟩ := h.approx _ (show l ≤ z-rootDist x y by linarith)
  exact ⟨Y,hy.mono (sites_mono (move_ball h.one hz)),by
    rw [show z-(l+rootDist x y) = z-rootDist x y-l by ring]; exact he⟩

theorem SqrtTail.spend (h : SqrtTail x d ν l M A)
    (hs : 0 ≤ s) (ha : ‖A‖ ≤ M*attenuation ν s) :
    SqrtTail x d ν (l+s) (M*attenuation ν s) A := by
  refine ⟨h.pos,le_add_of_le_of_nonneg h.one hs,ha,fun z hz => ?_⟩
  obtain ⟨Y,hy,he⟩ := h.approx z (by linarith)
  exact ⟨Y,hy,by rw [mul_assoc,← attenuation_add,show s+(z-(l+s)) = z-l by ring]; exact he⟩
end

section
variable {L H : ℕ} [NeZero L] [NeZero H] {x : Cell L H} {d : ℤ}
    {r ν M W : ℝ} {A : Action L H} {p : Pulse (Chamber L H)}

namespace RadialTerms

theorem norm (a : RadialTerms x r d M A) (hr : 0 ≤ r) : ‖A‖ ≤ M := by
  have he := (norm_sum_le (univ : Finset a.I) a.op).trans (le_trans
    (sum_le_sum fun i _ => le_mul_of_one_le_right (norm_nonneg _)
      (one_le_exp_iff.mpr (mul_nonneg hr (a.nn i)))) a.cost)
  rwa [a.total] at he

theorem tail (a : RadialTerms x r d M A) (hp : 0 < ν) (hv : ν ≤ r) :
    SqrtTail x d ν 1 M A := by
  refine ⟨hp,le_rfl,a.norm (hp.le.trans hv),fun z hz => ?_⟩
  let P := fun i => a.ρ i ≤ z^2
  refine ⟨∑ i ∈ univ.filter P, a.op i,Supported.sum (fun i hi =>
    (a.supported i).mono (sites_mono (inside_mono (mem_filter.mp hi).2 x))),?_⟩
  have he : A - ∑ i ∈ univ.filter P, a.op i = ∑ i ∈ univ.filter (fun i => ¬P i), a.op i :=
    sub_eq_iff_eq_add'.mpr ((sum_filter_add_sum_filter_not univ P a.op).trans a.total).symm
  rw [he]
  have h := sum_le_sum_of_subset_of_nonneg (f := fun i => ‖a.op i‖ * exp (r*a.ρ i))
    (subset_univ (univ.filter (fun i => ¬P i))) (fun _ _ _ => by positivity)
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (h.trans a.cost) (attenuation_pos ..).le))
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [mul_assoc,attenuation,← exp_add]
  have hi' : z^2 < a.ρ i := not_le.mp (mem_filter.mp hi).2
  apply le_mul_of_one_le_right (norm_nonneg _) (one_le_exp_iff.mpr ?_)
  linarith only [mul_le_mul hv (show z-1 ≤ a.ρ i by nlinarith) (sub_nonneg.mpr hz)
    (hp.le.trans hv)]

end RadialTerms

theorem JumpTerms.tail (b : JumpTerms p r M W) (hp : 0 < ν) (hv : ν ≤ r) (i : p.I) :
    SqrtTail (b.center i) (b.grade i) ν 1 M (p.op i) :=
  (b.terms i).tail hp hv
end

section
variable {L H : ℕ} [NeZero L] [NeZero H] {x y : Cell L H}
    {l ν M N : ℝ} {d : ℤ} {A B : Action L H}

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

end FCI.Bose.Relax
