module

public import FCI.WeakSignals

/-!
# A single pure state with many separated detectable sites
-/

@[expose] public section
noncomputable section
open Finset Real Filter
namespace FCI.Box
open Fock Cooling Signal

variable {L H : ℕ} [NeZero L] [NeZero H] {V W : Submodule ℂ (Space L H)}
  {ν l R δ : ℝ} {s : Finset (Cell L H)} {X : Cell L H → EndC L H} {v : Space L H}

theorem count_scale (hν : 0 < ν) (q : ℕ) (hd : 0 < δ) :
    ∃ R₀ ≥ (1:ℝ), ∀ R ≥ R₀, 98*R^4*(diagonalCost ν q * attenuation (ν/8) R) ≤ δ^3 := by
  obtain ⟨a,ha⟩ := eventually_atTop.1 (Mesh.poly_exp (98*diagonalCost ν q/δ^3) 4
    (show 0 < ν/8 by positivity))
  refine ⟨max a 1,le_max_right ..,fun R hR => ?_⟩
  have hh := ha R ((le_max_left ..).trans hR)
  rw [attenuation,neg_mul,exp_neg]
  field_simp at hh ⊢
  linarith only [hh]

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

end FCI.Box
