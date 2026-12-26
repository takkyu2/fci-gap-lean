module

public import FCI.Bose.Relax.Tails

/-!
# Time decay and the weighted commutator estimate for capped jumps
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Relax
open Box Screen Cooling

section
variable {L H : ℕ} [NeZero L] [NeZero H]
  {x : Cell L H} {p : Pulse (Chamber L H)} {X : Action L H} {r D C m t z : ℝ}

theorem MixingData.duration (h : MixingData p r D C)
    (hm : 1 ≤ m) (hx : Supported (sites (inside x m)) 0 X)
    (ht : 0 ≤ t) (hz : t ≤ z) :
    ∃ Y : Action L H, Supported (sites (inside x (window r D m z))) 0 Y ∧
      ‖p.transient t X - Y‖ ≤
      (2*edgeFactor r + mixCost r D C) * ‖X‖ * (m^2*timeFactor z) := by
  have he := ht.trans hz
  obtain ⟨A,ha,h₁⟩ := h.near hm hx he ht (by linarith)
  obtain ⟨B,hb,h₂⟩ := h.near hm hx he he (by linarith)
  refine ⟨_,ha.sub hb,?_⟩
  have h₃ := h.mix _ _ hm _ hx z he
  rw [norm_sub_rev] at h₃
  rw [Pulse.transient,sub_sub_sub_comm]
  have h₄ := norm_sub_le (p.run t X - A) (p.terminal X - B)
  have h₅ := norm_sub_le_norm_sub_add_norm_sub (p.terminal X) (p.run z X) B
  linarith only [h₁,h₂,h₃,h₄,h₅]
end

section
namespace MixingData
variable {L H : ℕ} [NeZero L] [NeZero H] {p : Pulse (Chamber L H)}
    {u : Cell L H} {X : Action L H} {r D C l ν M t : ℝ}

theorem transient_norm (h : MixingData p r D C) (hv : ν ≤ 1/3200)
    (hx : SqrtTail u 0 ν l M X) (ht : 0 ≤ t) :
    ‖p.transient t X‖ ≤ transientCost r D C * l^4 * M * attenuation ν t := by
  have hl := hx.one
  obtain ⟨Y,hy,hn,he⟩ := hx.bounded (show l ≤ l+t by linarith)
  rw [add_sub_cancel_left] at he
  have hp : 1 ≤ (l+t)^2 := one_le_pow₀ (by linarith)
  have hh := h.mix _ _ hp _ hy t ht
  change ‖p.transient t Y‖ ≤ _ at hh
  have hs := mul_le_mul hn (stretch_time hv hl ht)
    (mul_nonneg (sq_nonneg _) (timeFactor_pos _).le) (mul_nonneg (by norm_num) hx.nn)
  have hm := mixCost_nn r D h.rate.nn
  have hi := mul_le_mul_of_nonneg_left hs hm
  have ha := mul_nonneg hx.nn (attenuation_pos ν t).le
  have hk := mul_nonneg (mul_nonneg (edgeFactor_nn r) mixScale_pos.le)
    (mul_nonneg (pow_nonneg (zero_le_one.trans hl) 4) ha)
  unfold transientCost
  linarith only [hk,hi,hh,he,le_mul_of_one_le_left ha (one_le_pow₀ (n := 4) hl),
    h.gap.transient_change ht X Y,norm_le_norm_sub_add (p.transient t X) (p.transient t Y)]

theorem transient_space (h : MixingData p r D C) (hv : ν ≤ 1/3200)
    (hx : SqrtTail u 0 ν l M X) (ht : 0 ≤ t) {z : ℝ} (hz : l+shiftRadius r D+t ≤ z) :
    ∃ Y : Action L H, Supported (sites (inside u (z^2))) 0 Y ∧
      ‖p.transient t X - Y‖ ≤ transientCost r D C * M * attenuation ν (z-shiftRadius r D-l) := by
  have hl := hx.one
  have hh := shiftRadius_ge h.pos h.nn
  have hh' : l+shiftRadius r D ≤ z := by linarith
  obtain ⟨Y,hy,hn,he⟩ := hx.bounded (show l ≤ z-shiftRadius r D by linarith)
  have hp : 1 ≤ (z-shiftRadius r D)^2 := one_le_pow₀ (by linarith)
  obtain ⟨Z,hz,ha⟩ := h.duration hp hy ht (show t ≤ z by linarith)
  refine ⟨Z,hz.mono (sites_mono (inside_mono (window_square h.pos h.nn hl hh') u)),?_⟩
  have hs := mul_le_mul hn (stretch_space hx.pos hv h.pos h.nn hl hh')
    (mul_nonneg (sq_nonneg _) (timeFactor_pos _).le) (mul_nonneg (by norm_num) hx.nn)
  have hk := mul_le_mul_of_nonneg_left hs (add_nonneg
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (edgeFactor_nn r)) (mixCost_nn r D h.rate.nn))
  unfold transientCost
  linarith only [he,hk,ha,h.gap.transient_change ht X Y,
    norm_sub_le_norm_sub_add_norm_sub (p.transient t X) (p.transient t Y) Z]

theorem transient_tail (h : MixingData p r D C) (hv : ν ≤ 1/3200)
    (hx : SqrtTail u 0 ν l M X) (ht : 0 ≤ t) :
    SqrtTail u 0 ν (l+shiftRadius r D+t) (transientCost r D C * l^4 * M * attenuation ν t)
      (p.transient t X) := by
  refine ⟨hx.pos,by linarith [hx.one,shiftRadius_ge h.pos h.nn],h.transient_norm hv hx ht,
    fun z hz => ?_⟩
  obtain ⟨Y,hy,he⟩ := h.transient_space hv hx ht hz
  refine ⟨Y,hy,he.trans ?_⟩
  rw [mul_assoc _ (attenuation ν t),← attenuation_add,
    show t+(z-(l+shiftRadius r D+t)) = z-shiftRadius r D-l by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (transientCost_pos h.rate.nn).le (one_le_pow₀ hx.one)) hx.nn)
    (attenuation_pos ..).le

end MixingData
end

section
variable {L H : ℕ} [NeZero L] [NeZero H]
  {r W M l ν : ℝ} {p : Pulse (Chamber L H)}

namespace JumpTerms
variable (b : JumpTerms p r M W)

theorem fiber (y : Cell L H) :
    (∑ i ∈ univ.filter (fun i => b.center i = y), p.a i) ≤ W := by
  refine le_trans ?_ (b.price y)
  rw [sum_filter]
  refine sum_le_sum fun i _ => ?_
  split
  next he => simp [he,decay,sep_self]
  next => exact mul_nonneg (p.pos _) (decay_pos ..).le

theorem transfer (f : Cell L H → ℝ) (hf : ∀ y, 0 ≤ f y) :
    ∑ i, p.a i * f (b.center i) ≤ W * ∑ y, f y := by
  rw [← sum_fiberwise univ b.center,mul_sum]
  refine sum_le_sum fun y _ => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (b.fiber y) (hf y))
  rw [sum_mul]
  exact le_of_eq (sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2])

theorem schur (hv : 0 < ν) (hl : 1 ≤ l) (q : ℕ) {u : Cell L H → ℝ}
    (hu : ∀ x, 0 ≤ u x) (v : Chamber L H) :
    (∑ x, ∑ i, p.a i * (commWeight ν l q (rootDist x (b.center i)) * u x * ‖p.op i v‖)) ≤
      √W * (commTotal ν q * l^(q+4)) * √(∑ x, u x^2) * √(Cooling.val p.rate v) := by
  let f (x) (i) := commWeight ν l q (rootDist x (b.center i))
  have hr (x : Cell L H) : ∑ i, p.a i * f x i ≤ W * (commTotal ν q * l^(q+4)) :=
    (b.transfer (fun y => commWeight ν l q (rootDist x y))
      (fun _ => commWeight_nn ν hl q (rootDist_nn ..))).trans
        (mul_le_mul_of_nonneg_left (commWeight_sum hv hl q x) b.nn)
  have hc (i) : ∑ x, f x i ≤ commTotal ν q * l^(q+4) := by
    simp only [f,rootDist_symm _ (b.center i)]
    exact commWeight_sum hv hl q _
  refine (weightedSchur p.pos (fun _ _ => commWeight_nn ν hl q (rootDist_nn ..))
    hr hc hu (fun _ => norm_nonneg _)).trans_eq ?_
  have hk := mul_nonneg (commTotal_nn ν q)
    (pow_nonneg (zero_le_one.trans hl) (q+4))
  rw [sqrt_mul (mul_nonneg b.nn hk),sqrt_mul hk,sqrt_mul b.nn,p.rate_val]
  conv_rhs => rw [← sq_sqrt hk]
  ring

end JumpTerms
end

section
variable {L H : ℕ} {V : Submodule ℂ (Chamber L H)}
    {x : Cell L H} {ν l M : ℝ} {q : ℕ} {A B : Action L H} {d : ℤ}

def Kills (V : Submodule ℂ (Chamber L H)) (A : Action L H) := ∀ w ∈ V, A w = 0

theorem Kills.smul (h : Kills V A) (c : ℂ) : Kills V (c • A) :=
  fun w hw => by rw [smul_apply,h _ hw,smul_zero]

theorem Kills.square (h : Kills V A) : Kills V (star A*A) :=
  fun w hw => by rw [mul_apply_eq_comp,h _ hw,map_zero]

theorem Kills.comm (h : Kills V A) (k : Kills V B) : Kills V (A*B-B*A) :=
  fun w hw => by rw [sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,h _ hw,k _ hw,
    map_zero,map_zero,sub_self]

variable [NeZero L] [NeZero H]

def UnitTest (V : Submodule ℂ (Chamber L H)) (x : Cell L H) (ν : ℝ) (q : ℕ) (A : Action L H) :=
  Kills V A ∧ ∃ d l M, SqrtTail x d ν l M A ∧ M*l^q ≤ 1

def loadSet (V : Submodule ℂ (Chamber L H)) (x : Cell L H) (ν : ℝ) (q : ℕ)
    (v : Chamber L H) : Set ℝ := {s | ∃ A, UnitTest V x ν q A ∧ ‖A v‖^2 = s}

def loadAt (V : Submodule ℂ (Chamber L H)) (ν : ℝ) (q : ℕ) (v : Chamber L H) (x : Cell L H) :=
  √(sSup (loadSet V x ν q v))

def loadTotal (V : Submodule ℂ (Chamber L H)) (ν : ℝ) (q : ℕ) (v : Chamber L H) :=
  √(∑ x, loadAt V ν q v x ^ 2)

theorem UnitTest.zero (V : Submodule ℂ (Chamber L H)) (x : Cell L H) (hv : 0 < ν) (q : ℕ) :
    UnitTest V x ν q 0 :=
  ⟨fun _ _ => rfl,0,1,0,SqrtTail.of_support hv le_rfl (Supported.zero _ _) (by simp),by simp⟩

theorem UnitTest.contract (h : UnitTest V x ν q A) : ‖A‖ ≤ 1 := by
  obtain ⟨_,d,l,M,ha,hb⟩ := h
  exact ha.norm.trans ((le_mul_of_one_le_right ha.nn (one_le_pow₀ ha.one)).trans hb)

theorem loadSet_bdd (V : Submodule ℂ (Chamber L H)) (x : Cell L H) (ν : ℝ) (q : ℕ)
    (v : Chamber L H) : BddAbove (loadSet V x ν q v) := by
  refine ⟨‖v‖^2,?_⟩
  rintro _ ⟨A,ha,rfl⟩
  exact pow_le_pow_left₀ (norm_nonneg _) ((A.le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg v) ha.contract)) _

theorem loadAt_nn (V : Submodule ℂ (Chamber L H)) (ν : ℝ) (q : ℕ) (v : Chamber L H) (x : Cell L H) :
    0 ≤ loadAt V ν q v x := sqrt_nonneg _

theorem UnitTest.le (h : UnitTest V x ν q A) (v : Chamber L H) :
    ‖A v‖ ≤ loadAt V ν q v x :=
  (sqrt_sq (norm_nonneg _)).symm.trans_le
    (sqrt_le_sqrt (le_csSup (loadSet_bdd ..) ⟨A,h,rfl⟩))

theorem SqrtTail.load (h : SqrtTail x d ν l M A) (ha : Kills V A) (q : ℕ) (v : Chamber L H) :
    ‖A v‖ ≤ M*l^q * loadAt V ν q v x := by
  rcases h.nn.eq_or_lt with he|he
  · have hz : A = 0 := norm_eq_zero.mp (le_antisymm (h.norm.trans he.ge) (norm_nonneg _))
    rw [hz,zero_apply,norm_zero,← he,zero_mul,zero_mul]
  have hp := mul_pos he (pow_pos (zero_lt_one.trans_le h.one) q)
  let c := ((M*l^q)⁻¹:ℝ)
  have hc : ‖(c:ℂ)‖ = (M*l^q)⁻¹ := by rw [Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hp)]
  have ht : UnitTest V x ν q ((c:ℂ) • A) := by
    refine ⟨ha.smul _,d,l,_,h.smul _,?_⟩
    rw [hc,mul_assoc,inv_mul_cancel₀ hp.ne']
  have hi := ht.le v
  rwa [smul_apply,norm_smul,hc,inv_mul_le_iff₀ hp] at hi
end

section
variable {L H : ℕ} [NeZero L] [NeZero H] {p : Pulse (Chamber L H)}
    {V : Submodule ℂ (Chamber L H)} {r M W ν l N : ℝ} {x : Cell L H}
    {A : Action L H} {Y : Cell L H → Action L H}

def Quiet (p : Pulse (Chamber L H)) (V : Submodule ℂ (Chamber L H)) := Kills V p.rate

namespace JumpTerms
variable (b : JumpTerms p r M W)

theorem local_form (hd : Quiet p V) (hv : ν ≤ r) (ha : SqrtTail x 0 ν l N A)
    (hk : Kills V A) (hs : star A = A) (q : ℕ) (v : Chamber L H) :
    |Cooling.val (p.gen A) v| ≤ 6*N*M *
    ∑ i, p.a i * (commWeight ν l q (rootDist x (b.center i)) *
      loadAt V ν q v x * ‖p.op i v‖) := by
  refine (p.abs_form_comm hs v).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases he : p.a i = 0
  · simp only [he,zero_mul,mul_zero,le_refl]
  have hj : Kills V (p.op i) := fun w hw => (p.outcome_zero (hd w hw) i).resolve_left he
  have ho := (ha.commutator (b.tail ha.pos hv i)).load (hk.comm hj) q v
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ho (norm_nonneg _))
    (p.pos _)).trans_eq ?_
  unfold commWeight
  ring

include b in
theorem family_form (hd : Quiet p V) (hp : 0 < ν) (hv : ν ≤ r) (hl : 1 ≤ l)
    (hn : 0 ≤ N) (hm : 0 ≤ M)
    (ha : ∀ x, SqrtTail x 0 ν l N (Y x)) (hk : ∀ x, Kills V (Y x))
    (hs : ∀ x, star (Y x) = Y x) (q : ℕ) (v : Chamber L H) :
    ∑ x, |Cooling.val (p.gen (Y x)) v| ≤
      6*N*M * (√W * (commTotal ν q * l^(q+4)) * loadTotal V ν q v * √(Cooling.val p.rate v)) := by
  refine (sum_le_sum (s := univ) fun x _ => b.local_form hd hv
    (ha x) (hk x) (hs x) q v).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (b.schur hp hl q (loadAt_nn V ν q v) v) (by positivity)

end JumpTerms
end

end FCI.Bose.Relax
