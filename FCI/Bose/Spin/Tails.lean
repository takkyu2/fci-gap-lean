module

public import FCI.Bose.Bridge.Encode

/-!
# Square-root tails and local tests on hard-core spins
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Box Fock Screen Cooling Bridge

section
variable {L H : ℕ} [NeZero L] [NeZero H]

structure SqrtTail (x : Cell L H) (d : ℤ) (ν l B : ℝ) (A : EndC L H) : Prop where
  pos : 0 < ν
  one : 1 ≤ l
  norm : ‖A‖ ≤ B
  approx : ∀ z ≥ l, ∃ Y : EndC L H, Supported (sites (inside x (z^2))) d Y ∧
    ‖A-Y‖ ≤ B * attenuation ν (z-l)

namespace SqrtTail
variable {x : Cell L H} {A B : EndC L H} {ν l m M N z : ℝ} {d e : ℤ}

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
    ∃ Y : EndC L H, Supported (sites (inside x (z^2))) d Y ∧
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

variable {L H : ℕ} [NeZero L] [NeZero H] {x : Cell L H} {A B : EndC L H}
  {ν l M N : ℝ} {d e : ℤ}

theorem adj (h : SqrtTail x d ν l M A) :
    SqrtTail x (-d) ν l M (star A) := by
  have he (Y : EndC L H) : ‖star Y‖ = ‖Y‖ := by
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
    {l z s ν M N : ℝ} {d : ℤ} {A : EndC L H}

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
variable {L H : ℕ} {V : Submodule ℂ (Space L H)}
    {x : Cell L H} {ν l M : ℝ} {q : ℕ} {A B : EndC L H} {d : ℤ}

def Kills (V : Submodule ℂ (Space L H)) (A : EndC L H) := ∀ w ∈ V, A w = 0

theorem Kills.smul (h : Kills V A) (c : ℂ) : Kills V (c • A) :=
  fun w hw => by rw [smul_apply,h _ hw,smul_zero]

theorem Kills.square (h : Kills V A) : Kills V (star A*A) :=
  fun w hw => by rw [mul_apply_eq_comp,h _ hw,map_zero]

theorem Kills.comm (h : Kills V A) (k : Kills V B) : Kills V (A*B-B*A) :=
  fun w hw => by rw [sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,h _ hw,k _ hw,
    map_zero,map_zero,sub_self]
end

section
variable {L H : ℕ} [NeZero L] [NeZero H]
def Tests (V : Submodule ℂ (Space L H)) (ν l N : ℝ) (Y : Cell L H → EndC L H) :=
  ∀ x, SqrtTail x 0 ν l N (Y x) ∧ Kills V (Y x) ∧ star (Y x) = Y x
end

section
variable {L H : ℕ} [NeZero L] [NeZero H]

def FormBound (V : Submodule ℂ (Space L H)) (ν : ℝ) (q : ℕ) (v : Space L H) (b : ℝ) :=
  ∀ (l M : ℝ) (Y : Cell L H → EndC L H), Tests V ν l M Y →
    |∑ x, Cooling.val (Y x) v| ≤ b * l^(q+8) * M
end

section
variable {L H : ℕ} [NeZero L] [NeZero H]
variable {p : Pulse (Space L H)} {P : LocalRates} {V : Submodule ℂ (Space L H)}
    {v : Space L H} {b c ν : ℝ} {q : ℕ}

theorem FormBound.mono (h : FormBound V ν q v b) (he : b ≤ c) :
    FormBound V ν q v c := by
  intro l M Y hy
  exact (h _ _ _ hy).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (pow_nonneg (zero_le_one.trans (hy 0).1.one) _)) (hy 0).1.nn)
end

variable {L H N n : ℕ} [NeZero L] [NeZero H] {t : Twist} {x : Cell L H}
    {l m ν M b : ℝ} {d : ℤ} {A : EndC L H} {X : Relax.Action L H}
    {V : Submodule ℂ (Space L H)} {q : ℕ}

theorem SqrtTail.encode (h : SqrtTail x d ν l M A) :
    Relax.SqrtTail x d ν l M (Bridge.encode A) := by
  refine ⟨h.pos,h.one,by rw [encode_norm]; exact h.norm,fun z hz => ?_⟩
  obtain ⟨Y,hy,he⟩ := h.approx z hz
  exact ⟨_,encode_supported hy,by rw [← map_sub,encode_norm]; exact he⟩

theorem read_tail (h : Relax.SqrtTail x d ν l M X) :
    SqrtTail x d ν l M (Bridge.read X) := by
  refine ⟨h.pos,h.one,(read_le _).trans h.norm,fun z hz => ?_⟩
  obtain ⟨Y,hy,he⟩ := h.approx z hz
  exact ⟨_,read_supported hy,by rw [← map_sub]; exact (read_le _).trans he⟩

end FCI.Bose.Spin
