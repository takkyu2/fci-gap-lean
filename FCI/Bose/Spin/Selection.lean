module

public import FCI.Bose.Spin.Curvature

/-!
# Amplification and simultaneous detection at separated sites
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Box Fock Screen Cooling Signal

section
variable {L H : ℕ} [NeZero L] [NeZero H] {V W : Submodule ℂ (Space L H)}
  {ν l R δ : ℝ} {s : Finset (Cell L H)} {X : Cell L H → EndC L H} {v : Space L H}

variable {x : Cell L H} {A : EndC L H}

theorem Detector.fifth (h : Detector V W x ν l 1 A) :
    Detector V W x ν l 81 (Signal.fifth A) := by
  have hs := h.square.square
  refine ⟨h.toPreserves.mul hs.toPreserves,?_,?_⟩
  · simp only [Signal.fifth,star_mul,h.symm,mul_assoc]
  · simpa only [Signal.fifth,zero_add,show (3:ℝ)*1*(3*(3*1*1)*(3*1*1))=81 by norm_num]
      using h.tail.mul hs.tail

theorem Detector.boostStep (h : Detector V W x ν l 1 A) :
    Detector V W x ν (l+Box.boostStep ν) 1 (amp A) := by
  have he : Detector V W x ν l 12 (amp A) :=
    (((h.scale 9).sub h.fifth).scale (1/8)).mono le_rfl (by norm_num)
  have hk : 12*attenuation ν (Box.boostStep ν) = 1 := by
    rw [Box.boostStep,attenuation,neg_mul,mul_div_cancel₀ _ h.tail.pos.ne',exp_neg,
      exp_log (by norm_num : (0:ℝ) < 12)]
    norm_num
  have hh := he.tail.spend (boostStep_pos h.tail.pos).le (by rw [hk]; exact amp_norm h.symm h.tail.norm)
  rw [hk] at hh
  exact ⟨he.toPreserves,he.symm,hh⟩

theorem Detector.boost (h : Detector V W x ν l 1 A) (n : ℕ) :
    Detector V W x ν (l+n*Box.boostStep ν) 1 (Signal.boost n A) := by
  induction n with
  | zero => simpa only [Signal.boost,Function.iterate_zero_apply,Nat.cast_zero,zero_mul,add_zero] using h
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,Signal.boost,Function.iterate_succ_apply']
    exact ih.boostStep

theorem Detects.fourth (h : Detects V W ν l 1 s X) (hν : 0 < ν) (hl : 1 ≤ l)
    (hw : v ∈ W) (hn : ‖v‖ = 1) (q n : ℕ) :
    ∑ x ∈ s, Cooling.val (X x) v ≤
      (8/9)^n*(l+n*boostStep ν)^q*demand V W ν q +
      16^n * ∑ x ∈ s, ‖X x (X x v)‖^2 := by
  have hu : Detects V W ν (l+n*boostStep ν) 1 s (fun x => Signal.boost n (X x)) :=
    fun x hx => (h x hx).boost n
  have hs := boostStep_pos hν
  have he := hu.sum (le_add_of_le_of_nonneg hl (by positivity)) zero_lt_one hw hn q
  refine (sum_le_sum fun x hx => boost_value (h x hx).symm (h x hx).tail.norm n v).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  rw [one_mul] at he
  exact add_le_add (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left he (by positivity)) le_rfl
end

section
variable {L H : ℕ} [NeZero L] [NeZero H] {V W : Submodule ℂ (Space L H)}
  {ν l R δ : ℝ} {s : Finset (Cell L H)} {X : Cell L H → EndC L H} {v : Space L H}

theorem Detects.second (h : Detects V W ν l 1 s X) (hl : 1 ≤ l)
    (hw : v ∈ W) (hn : ‖v‖ = 1) (q : ℕ) :
    ∑ x ∈ s, ‖X x v‖^2 ≤ 3*l^q*demand V W ν q := by
  have he : Detects V W ν l 3 s (fun x => X x * X x) := by
    intro x hx
    simpa only [mul_one] using (h x hx).square
  exact (sum_congr rfl fun x hx => ((h x hx).square_val v).symm).trans_le
    (he.sum hl (by norm_num) hw hn q)

variable {q : ℕ}

theorem strong_score (hν : 0 < ν) (q : ℕ) :
    ∃ δ ∈ Set.Ioc (0:ℝ) 1, ∀ {L H : ℕ} [NeZero L] [NeZero H]
      {V W : Submodule ℂ (Space L H)} {s : Finset (Cell L H)}
      {X : Cell L H → EndC L H} {v : Space L H} {l : ℝ},
      Detects V W ν l 1 s X → 1 ≤ l → v ∈ W → ‖v‖ = 1 →
      demand V W ν q*l^q/2 < ∑ x ∈ s, Cooling.val (X x) v →
      δ * demand V W ν q*l^q ≤ Signal.score X s δ v := by
  obtain ⟨n,ha⟩ := boost_iterations hν q
  let δ : ℝ := (16*16^n)⁻¹
  have hp : 0 < δ := by unfold δ; positivity
  refine ⟨δ,⟨hp,inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le
    (by norm_num) (one_le_pow₀ (by norm_num)))⟩,?_⟩
  intro L H _ _ V W s X v l h hl hw hn hb
  have hf := h.fourth hν hl hw hn q n
  have hd := (demand_bounds V W ν q).1
  have hu := mul_le_mul_of_nonneg_right (ha l hl) hd
  have hg : 4*δ*demand V W ν q*l^q ≤ ∑ x ∈ s, ‖X x (X x v)‖^2 := by
    unfold δ
    field_simp
    linarith only [hu,hb,hf]
  rw [Signal.score,sum_add_distrib,sum_sub_distrib,← mul_sum]
  refine le_add_of_le_of_nonneg ?_ (sum_nonneg (fun _ _ => by positivity))
  linarith only [hg,mul_le_mul_of_nonneg_left (h.second hl hw hn q) hp.le]
end

section
variable {L H : ℕ} [NeZero L] [NeZero H] {V W : Submodule ℂ (Space L H)}
  {ν l R δ : ℝ} {s : Finset (Cell L H)} {X : Cell L H → EndC L H} {v : Space L H}

private theorem count_bound {D F G k : ℝ} {q : ℕ} (hd : 0 < δ) (hl : 1 ≤ l)
    (hp : 0 ≤ D) (ha : δ*D*l^q ≤ 49*R^4*F)
    (hb : δ^2*F ≤ G*D + 2*δ^2*k) (hc : 98*R^4*G ≤ δ^3) :
    δ*D*l^q ≤ 196*R^4*k := by
  have hx : 98*R^4*G*D ≤ δ^3*D*l^q := (mul_le_mul_of_nonneg_right hc hp).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl))
  apply le_of_mul_le_mul_left _ (pow_pos hd 2)
  linarith only [mul_le_mul_of_nonneg_left ha (sq_nonneg δ),hx,
    mul_le_mul_of_nonneg_left hb (show 0 ≤ 49*R^4 by positivity)]

structure Spots (V W : Submodule ℂ (Space L H)) (ν l R δ : ℝ)
    (s : Finset (Cell L H)) (X : Cell L H → EndC L H) (v : Space L H) : Prop where
  apart : Spaced s R
  family : Detects V W ν l 1 s X
  mem : v ∈ W
  norm : ‖v‖ = 1
  hit : ∀ x ∈ s, δ/4 ≤ ‖X x v‖^2

theorem strong_sites (hν : 0 < ν) (q : ℕ) :
    ∃ δ ∈ Set.Ioc (0:ℝ) 1, ∃ R₀ ≥ (1:ℝ), ∀ {L H : ℕ} [NeZero L] [NeZero H]
      (V W : Submodule ℂ (Space L H)), 0 < demand V W ν q →
      ∃ l ≥ (1:ℝ), demand V W ν q*l^q ≤ 2*L*H ∧ ∀ R ≥ R₀, 4*l ≤ R →
        ∃ s X v, Spots V W ν l R δ s X v ∧
          δ*demand V W ν q*l^q ≤ 196*R^4*s.card := by
  obtain ⟨δ,hd,ha⟩ := strong_score hν q
  obtain ⟨R₀,hr,hc⟩ := count_scale hν q hd.1
  refine ⟨δ,hd,R₀,hr,?_⟩
  intro L H _ _ V W hp
  obtain ⟨l,hl,s,X,h,v,hw,hn,hb⟩ := high_signal hp
  have hh := ha h hl hw hn hb
  refine ⟨l,hl,?_,fun R hR h₄ => ?_⟩
  · have he : ∑ x ∈ s, Cooling.val (X x) v ≤ L*(H:ℝ) := by
      have ht : (s.card:ℝ) ≤ L*(H:ℝ) := by
        simpa [Cell] using (Nat.cast_le.mpr (card_le_univ s) :
          (s.card:ℝ) ≤ Fintype.card (Cell L H))
      refine (sum_le_sum (g := fun _ => (1:ℝ)) fun x hx => ?_).trans (by simpa using ht)
      exact ((le_abs_self _).trans (val_bound _ _)).trans (by rw [hn,one_pow,mul_one]; exact (h _ hx).tail.norm)
    linarith only [he,hb]
  let f := fun x => ‖X x (X x v)‖^2 - δ*‖X x v‖^2 + δ/2*(‖X x v‖^2)^2
  obtain ⟨t,ht,hsp,he⟩ := packing s f (hr.trans hR)
  obtain ⟨w,hm⟩ := Signal.maximum X t δ hw hn
  have h' : Detects V W ν l 1 t X := fun x hx => h x (ht hx)
  have hδ : δ ∈ Set.Icc (0:ℝ) 1 := ⟨hd.1.le,hd.2⟩
  have hj := hm.count hδ fun x hx =>
    ⟨(h' x hx).symm,(h' x hx).tail.norm,(h' x hx).acts⟩
  have hg := h'.curvature hsp hν hl h₄ hδ hm.1 hm.2.1 q
  let u := t.filter fun x => δ/4 ≤ ‖X x w‖^2
  have hu : u ⊆ t := filter_subset _ _
  refine ⟨u,X,w,⟨hsp.mono hu,fun x hx => h' _ (hu hx),hm.1,hm.2.1,fun x hx =>
    (mem_filter.mp hx).2⟩,?_⟩
  exact count_bound hd.1 hl hp.le (hh.trans (he.trans
    (mul_le_mul_of_nonneg_left (hm.2.2 v hw hn) (by positivity))))
    (hj.trans (add_le_add hg le_rfl)) (hc R hR)
end

end FCI.Bose.Spin
