module

public import FCI.Bose.Arc.Drive

/-!
# Composing short exact chords without accumulating the mesh size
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

structure Crossing {a : Site} (p : Plan L H) (k : Book a) (w : Bandpass) (B s t : ℝ)
    (U : EndD L H) : Prop where
  unit : U ∈ unitary (EndD L H)
  charge : Commute (number L H) U
  lands : ∀ v : Double L H, p.ham a s v = 0 → p.ham a t (U v) = 0
  still : ∀ {m c b}, Inside a p m c (b^2) → 4 ≤ b → ∀ {A : EndD L H},
    Spin.Supported (towers (inside c ((b/4)^2))) 0 A →
    ‖Flow.pull U A - A‖ ≤ (t-s) * k.fee w B b * ‖A‖

theorem Crossing.id (p : Plan L H) (k : Book a) (w : Bandpass) (B s : ℝ) :
    Crossing p k w B s s 1 :=
  ⟨one_mem _,Commute.one_right _,fun v hv => by rwa [one_apply_eq_self],fun _ _ _ => by
    simp [Flow.pull_one]⟩

theorem Crossing.join (h : Crossing p k w B s t U) (g : Crossing p k w B t l Y) :
    Crossing p k w B s l (Y*U) := by
  refine ⟨mul_mem g.unit h.unit,g.charge.mul_right h.charge,fun v hv =>
    g.lands _ (h.lands v hv),fun {m c b} hx hb {A} ha => ?_⟩
  have he : Flow.pull (Y*U) A = Flow.pull U (Flow.pull Y A) := by
    simp only [Flow.pull_apply,star_mul,mul_assoc]
  rw [he]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (Flow.pull U A) _).trans
  rw [← map_sub]
  exact (add_le_add ((Flow.pull_norm h.unit _).trans (g.still hx hb ha))
    (h.still hx hb ha)).trans_eq (by ring)

theorem Book.short (k : Book a) (w : Bandpass) (h : Safe a p B)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) (hst : s ≤ t)
    (he : ‖p.ham a t-p.ham a s‖*w.mass ≤ (1/50)/8) :
    Crossing p k w B s t (track w (p.ham a s) (p.ham a t-p.ham a s) 1) := by
  let H₀ := p.ham a s
  let W := p.ham a t-p.ham a s
  have hh : star H₀ = H₀ := h.ham_self hs
  have hw : star W = W := by unfold W; rw [star_sub,h.ham_self ht,h.ham_self hs]
  have hu := track_unit w hh hw
  refine ⟨hu 1,track_commutes w self_number hh (h.number hs) hw
    ((h.number ht).sub_right (h.number hs)) 1,fun v hv =>
    Arc.chord w (h.floor hs) (h.floor ht) he hv,fun {m c b} hg hb {A} ha => ?_⟩
  let F := fun u => Flow.pull (track w H₀ W u) A
  let G := fun u => Flow.pull (track w H₀ W u) (adjointAction A (drive w H₀ W u))
  have hd (v : ℝ) : HasDerivAt F (G v) v := by
    simpa only [zero_add,action] using!
      (drive_driven w hh hw).pull_deriv (hasDerivAt_const v A)
  have hg' (v : ℝ) (hv : v ∈ Set.Icc (0:ℝ) 1) :
      ‖G v‖ ≤ (t-s)*k.fee w B b*‖A‖ := by
    have hz := k.generator_bound w h hg hs ht hb ha hv
    rw [abs_of_nonneg (sub_nonneg.mpr hst)] at hz
    exact (Flow.pull_norm (hu v) _).trans hz
  have hx := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun v _ => (hd v).hasDerivWithinAt) hg'
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  unfold F at hx
  rw [track_init w hh hw,Flow.pull_one,sub_zero,norm_one,mul_one] at hx
  exact hx

theorem Book.across (k : Book a) (w : Bandpass) (h : Safe a p B) :
    ∃ U, Crossing p k w B 0 1 U := by
  let Q := k.steps L H B*w.mass
  have hq : 0 ≤ Q := mul_nonneg (k.steps_nn L H h.nn) w.mass_nn
  let r := (1/50/8)/(Q+1)
  have hr : 0 < r := by unfold r; positivity
  apply Flow.propagate (P:=fun t => ∃ U, Crossing p k w B 0 t U) hr
    ⟨1,Crossing.id p k w B 0⟩ _ 1 (Set.right_mem_Icc.mpr zero_le_one)
  intro s hs ih t ht ht'
  have ht₁ : t ∈ Set.Icc (0:ℝ) 1 := ⟨hs.1.trans ht.1,ht'⟩
  obtain ⟨U,hU⟩ := ih s (Set.right_mem_Icc.mpr hs.1)
  refine ⟨_,hU.join (k.short w h hs ht₁ ht.1 ?_)⟩
  apply (mul_le_mul_of_nonneg_right (k.chord h hs ht₁) w.mass_nn).trans
  rw [abs_of_nonneg (sub_nonneg.mpr ht.1),mul_right_comm]
  have hw : t-s ≤ r := by linarith [ht.2]
  exact (mul_le_mul (show Q ≤ Q+1 from le_add_of_nonneg_right zero_le_one) hw
    (sub_nonneg.mpr ht.1) (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity))

end FCI.Bose.Canonical.Arc
