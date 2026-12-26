module

public import FCI.Bose.Spin.PatchBudget
public import FCI.Bose.Spin.Labels
public import FCI.PatchCount

/-!
# Local detection on a patch inside a larger torus
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin.Patch
open Box _root_.FCI.Frame Cooling Fock Screen Harmonic Box.Patch
open scoped Fin.CommRing

section
variable {L H D : ℕ} [NeZero L] [NeZero H] [NeZero D]
    {hL : L ≤ D} {hH : H ≤ D} {v u : Space L H} {w : Space D D}
    {V W : Submodule ℂ (Space L H)} {x : Cell L H}
    {r l δ z R : ℝ} {X : EndC L H}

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
end

section
variable {L H D : ℕ} [NeZero L] [NeZero H] [NeZero D]
    {hL : L ≤ D} {hH : H ≤ D} {v u : Space L H} {w : Space D D}
    {V W : Submodule ℂ (Space L H)} {x : Cell L H}
    {r l δ z R : ℝ} {X : EndC L H}

theorem embedded_test (a : Fibres (orb (embed hL hH))) (h : LocalTest x z X)
    (hx : Mesh.Clear x R) (hz : z^2 ≤ R) :
    LocalTest (embed hL hH x) z (a.includeOp X) := by
  refine ⟨(a.support h.supp).mono ?_,(a.contract X).trans h.norm,
    by rw [← a.include_star,h.symm]⟩
  intro i hi
  obtain ⟨⟨y,j⟩,hy,rfl⟩ := mem_map.mp hi
  have hb : sep x y ≤ z^2 := (mem_filter.mp (mem_product.mp hy).1).2
  exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,
    (inside_sep hx hL hH (hb.trans hz)).trans hb⟩,mem_univ _⟩

theorem contrast (a : Fibres (orb (embed hL hH))) (h : Detector V W x r l 1 X)
    (hv : ‖v‖ = 1) (hu : ‖u‖ = 1) (hg : u ∈ V) (hw : ‖w‖ = 1)
    (hit : δ/4 ≤ ‖X v‖^2) (hz : l ≤ z) (he : 3*attenuation r (z-l) ≤ δ/16)
    (hx : Mesh.Clear x R) (hr : z^2 ≤ R) :
    ∃ Y : EndC D D, LocalTest (embed hL hH x) z Y ∧
      δ/4 ≤ averageValue (a.replace v w) Y - averageValue (a.replace u w) Y := by
  obtain ⟨Y,hY,hc⟩ := test_diff h hv hu hg hit hz he
  refine ⟨_,embedded_test a hY hx hr,?_⟩
  rwa [averageValue,averageValue,a.inside_value _ v hw,a.inside_value _ u hw]
end

section
variable {D J n : ℕ} [NeZero D] {t : Twist}
    {b : Station D D} {P : LocalRates} {m z a M R δ : ℝ}
    {x : Cell D D} {X : EndC D D}

theorem buffer (h : SqrtTail x 0 P.ν a M X) (hr : a ≤ R)
    (hv : ‖X‖ ≤ 1) (hm : M*attenuation P.ν (R-a) ≤ 1) :
    SqrtTail x 0 P.ν R 1 X := by
  refine ⟨h.pos,h.one.trans hr,hv,fun w hw => ?_⟩
  obtain ⟨Y,hy,he⟩ := h.approx w (hr.trans hw)
  refine ⟨Y,hy,he.trans ?_⟩
  rw [show w-a = R-a+(w-R) by ring,attenuation_add,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hm (attenuation_pos ..).le

theorem sensor_size (h : SignalData P b t J P.ν m) (hz : 1 ≤ z) (hm : z^2 ≤ m)
    (hx : LocalTest x z X) : ‖sensor b (ground D D t J) X‖ ≤ 48 := by
  have hc := (h.distinguish.correction (attenuation_pos ..).le le_rfl
    h.pos hz hm hx.supp hx.norm).norm
  have he : ‖mean2 (ground D D t J) X • (1:EndC D D)‖ ≤ 12 := by
    rw [norm_smul]
    have hi : ‖(1:EndC D D)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [one_apply_eq_self,one_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hi).trans
      ((mean2_bound (Bose.ground_two h.physical _) _).trans hx.norm)
  unfold sensor
  refine (norm_sub_le ..).trans ((add_le_add ((norm_sub_le ..).trans (add_le_add
    ((b.terminal_bound X).trans hx.norm) he)) hc).trans ?_)
  norm_num
end

section
variable {D J n : ℕ} [NeZero D] {t : Twist}
    {b : Station D D} {P : LocalRates} {m z a M R δ : ℝ}
    {x : Cell D D} {X : EndC D D}

def meter (b : Station D D) (t : Twist) (J : ℕ) (X : EndC D D) :=
  (Complex.ofReal (48:ℝ)⁻¹) • sensor b (ground D D t J) X

theorem meter_tail (h : SignalData P b t J P.ν m) (ha : Stretches P a)
    (hz : 1 ≤ z) (hm : z^2 ≤ m) (hx : LocalTest x z X) :
    SqrtTail x 0 P.ν (a*z) 1 (meter b t J X) := by
  have hu := h.tail hz hm hx.supp hx.norm
  have ht := hu.smul (Complex.ofReal (48:ℝ)⁻¹)
  have he := ha.2 z hz
  apply buffer ht he.1
  · rw [norm_smul]
    norm_num
    linarith only [sensor_size h hz hm hx]
  · have hk : ‖(Complex.ofReal (48:ℝ)⁻¹)‖ ≤ 1 := by norm_num
    rw [mul_assoc]
    exact (mul_le_of_le_one_left (mul_nonneg hu.nn (attenuation_pos ..).le) hk).trans he.2

theorem meter_kills (h : SignalData P b t J P.ν m) (hx : LocalTest x z X) :
    Kills (ground D D t J) (meter b t J X) :=
  (sensor_kills h.twist hx.supp.conserves J).smul _

theorem meter_value (h : SignalData P b t J P.ν m) (hx : LocalTest x z X)
    {v : Space D D} (hn : n < J) (hv : v ∈ ground D D t n) :
    Net.offsetMean (ground D D t J) v X = 48 * Cooling.val (meter b t J X) v := by
  unfold meter
  rw [val_smul,sensor_value h.twist hx.supp.conserves hn hv]
  ring

theorem meter_small (h : SignalData P b t J P.ν m) (hx : LocalTest x z X)
    (hm : z^2 ≤ m) {v : Space D D} (hv : v ∈ ground D D t J) :
    |Net.offsetMean (ground D D t J) v X| ≤ attenuation P.ν (√(2*(D+(D:ℝ))))*12*‖v‖^2 :=
  (h.distinguish x X (hx.supp.mono (sites_mono (inside_mono hm x))) hx.symm v hv).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx.norm (attenuation_pos ..).le)
      (sq_nonneg _))
end

end FCI.Bose.Spin.Patch
