module

public import FCI.Bose.Arc.Return
public import FCI.CellScalar

/-!
# Reading the transported neutral observable at either end
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Canonical.Arc
open Cooling Box Screen Fock Flow Flow.Resolution MeasureTheory Metric Radius
open _root_.FCI.Frame
variable {L H : ℕ} [NeZero L] [NeZero H] {c x : Cell L H} {a : Site}
variable {p : Plan L H} {m : Bool} {B s t l : ℝ}
variable {b : ℝ} {A U Y : EndD L H} {k : Book a} {w : Bandpass}
variable {n : ℕ} {v : Space L H} {T : EndC L H}
variable {X : EndC L H} {r : ℝ}

def jump (a : Site) (m : Bool) : Cell L H := if m then cellOf L H a else 0

omit [NeZero L] [NeZero H] in
theorem final_phase (p : Plan L H) (a : Site) (i : Index L H) :
    p.light a 1 i = Complex.exp (p.bias i.1) := by
  rw [Plan.light,phaseAt,Complex.ofReal_one,one_mul,Complex.exp_sub,skew_lattice,
    Complex.exp_int_mul_two_pi_mul_I,div_one]

theorem Inside.uniform (g : Inside a p true c l) (i : Index L H) (hi : sep c i.1 ≤ l) :
    p.light a 1 i = p.light a 1 (c,0) := by
  have he := g.slope rfl c (short (i.1-c)) (by rw [sep_self,zero_add]; exact hi)
  rw [short_projects,add_sub_cancel,skew_lattice] at he
  rw [final_phase,final_phase,sub_eq_iff_eq_add.mp he,Complex.exp_add,
    Complex.exp_int_mul_two_pi_mul_I,one_mul]

theorem Passage.observe (h : Passage a p B) (g : Inside a p m c l)
    (ha : Spin.Supported (sites (inside c l)) 0 X) :
    ∃ Y : EndD L H, Spin.Supported (towers (inside c l)) 0 Y ∧ ‖Y‖ ≤ ‖X‖ ∧
      (∀ v, Y (p.enter.op v) = p.enter.op (X v)) ∧
      (∀ v, Y ((p.leave a).op v) = (p.leave a).op (translate p.t (jump a m) X v)) := by
  obtain ⟨F⟩ := Spin.fibres (layer L H m)
  have hm (i) (hi : i ∈ sites (inside c l)) : sep c i.1 ≤ l :=
    (mem_filter.mp (mem_product.mp hi).1).2
  have hq (i) (hi : i ∈ sites (inside c l)) (s) (hs : s ∈ Set.Icc (0:ℝ) 1) :
      p.mask m s i.1 = 1 := (g.exactMask _ (hm i hi) m s hs).trans (ite_eq_left rfl)
  refine ⟨F.includeOp X,(F.support ha).mono ?_,F.contract _,?_⟩
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    exact mem_product.mpr ⟨mem_univ m,hj⟩
  have h₀ := fun i hi => hq i hi _ (Set.left_mem_Icc.mpr zero_le_one)
  have h₁ := fun i hi => hq i hi _ (Set.right_mem_Icc.mpr zero_le_one)
  cases m
  · simp only [jump,Bool.false_eq_true,↓reduceIte,translate_zero _ ha]
    exact ⟨fixed_lift 0 h.first.iso h₀ F ha, fixed_lift _ h.last.iso h₁ F ha⟩
  · exact ⟨initial_lift h.first.iso h₀ F ha,final_lift h.last.iso h₁
      (fun i hi => g.uniform i (hm i hi)) (h.toSafe.light 1 (c,0)) F ha⟩

theorem Inside.narrow (g : Inside a p m c l) (he : s ≤ l) : Inside a p m c s :=
  ⟨fun x hx => g.route x (hx.trans he),fun x hx => g.exactMask x (hx.trans he),
    fun hm x d hx => g.slope hm x d (hx.trans he)⟩

theorem Passage.strict (h : Passage a p B) (g : Crossing p k w B 0 1 U)
    (ht : Returns a p U T) (hx : Inside a p m c (b^2)) (hb : 4 ≤ b)
    (hv : Dark p.t n v) (hn : ‖v‖ = 1)
    (ha : Spin.Supported (sites (inside c ((b/4)^2))) 0 X) :
    |‖X v‖ - ‖translate p.t (jump a m) X (T v)‖| ≤ k.fee w B b * ‖X‖ := by
  obtain ⟨Y,hy,hd,hi,hf⟩ := h.observe (hx.narrow (by nlinarith [sq_nonneg b])) ha
  have he := g.still hx hb hy
  rw [sub_zero,one_mul] at he
  have eq : ‖Flow.pull U Y (p.enter.op v)‖ = ‖translate p.t (jump a m) X (T v)‖ := by
    rw [Flow.pull_apply,mul_apply_eq_comp,mul_apply_eq_comp,unit_vec (unit_star g.unit),
      ← (ht.2 hv).2,hf,h.last.iso.norm]
  rw [← eq,← h.first.iso.norm (X v),← hi,abs_sub_comm]
  apply (abs_norm_sub_norm_le _ _).trans
  rw [← sub_apply]
  apply (ContinuousLinearMap.le_opNorm _ _).trans
  rw [h.first.iso.norm,hn,mul_one]
  exact he.trans (mul_le_mul_of_nonneg_left hd (k.fee_nn w h.nn b))

theorem Passage.signal (h : Passage a p B) (g : Crossing p k w B 0 1 U)
    (ht : Returns a p U T) (hx : Inside a p m c (b^2)) (hb : 4 ≤ b) (hl : 8*l ≤ b)
    (hv : Dark p.t n v) (hn : ‖v‖ = 1) (ha : Spin.SqrtTail c 0 r l 1 X) :
    |‖X v‖^2 - ‖translate p.t (jump a m) X (T v)‖^2| ≤
      4*(k.fee w B b + attenuation r (b/8)) := by
  let D := translate p.t (jump (L:=L) (H:=H) a m)
  have hd (O) : ‖D O‖ ≤ ‖O‖ := Flow.pull_norm (shift_isometry ..) _
  have he (O : EndC L H) : ‖O v‖ ≤ ‖O‖ := by
    simpa only [hn,mul_one] using O.le_opNorm v
  have hf (O : EndC L H) : ‖D O (T v)‖ ≤ ‖O‖ := by
    apply (D O).le_opNorm _ |>.trans
    rw [unit_vec ht.1,hn,mul_one]
    exact hd _
  obtain ⟨Y,hy,hnY,heY⟩ := ha.bounded (z:=b/4) (by linarith)
  rw [one_mul] at heY
  have hY := heY.trans (attenuation_mono ha.pos.le (show b/8 ≤ b/4-l by linarith))
  have h₁ : |‖X v‖ - ‖Y v‖| ≤ attenuation r (b/8) :=
    (abs_norm_sub_norm_le _ _).trans ((he (X-Y)).trans hY)
  have h₂ : |‖D X (T v)‖ - ‖D Y (T v)‖| ≤ attenuation r (b/8) := by
    apply (abs_norm_sub_norm_le _ _).trans
    rw [← sub_apply,← map_sub]
    exact (hf _).trans hY
  have h₃ := (h.strict g ht hx hb hv hn hy).trans
    (mul_le_mul_of_nonneg_left hnY (k.fee_nn w h.nn b))
  have h₄ : |‖X v‖ - ‖D X (T v)‖| ≤ 2*(k.fee w B b + attenuation r (b/8)) := by
    rw [abs_sub_comm] at h₂
    exact (abs_sub_le _ ‖Y v‖ _).trans ((add_le_add h₁ ((abs_sub_le _ ‖D Y (T v)‖ _).trans
      (add_le_add h₃ h₂))).trans_eq (by ring))
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact (mul_le_mul (add_le_add ((he _).trans ha.norm) ((hf _).trans ha.norm)) h₄
    (abs_nonneg _) (by norm_num)).trans_eq (by ring)

end FCI.Bose.Canonical.Arc
