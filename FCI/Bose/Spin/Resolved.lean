module

public import FCI.Bose.Spin.Amplify

/-!
# Spectral isolation of the carried plane and charged operator estimates
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Cooling Box Screen Fock Flow Flow.Resolution MeasureTheory Metric Radius Filtering

section
variable {L H N : ℕ} [NeZero L] [NeZero H] {K μ δ r M j a ε η s m b ρ : ℝ}
  {A B W : EndC L H} {T : Submodule ℂ (Space L H)} {x : Cell L H} {t : Twist}
  {hr : 0 < r} {w : Filtering.Window δ}

theorem Guided.invariant (h : Guided w hr N t M j a ε η A W)
    (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Stable (carried (track w A W s) (Bose.ground L H t N)) (Flow.ramp A W s) := by
  let V := Bose.ground L H t N
  let i : Fin (finrank ℂ V) := ⟨0,by rw [show finrank ℂ V = 2 from h.readable.rank]; decide⟩
  let e := stdOrthonormalBasis ℂ V
  have hi := (h.initial.continue_path w h.path.hw (e i).property h.width h.small
    (fun _ hu => h.derivative (e i).property (e.norm_eq_one i) hu) s hs).1
  rintro _ ⟨v,rfl⟩
  have hv := hi v.val v.property
  rw [rotate,Flow.pull_apply,mul_apply_eq_comp,mul_apply_eq_comp] at hv
  exact ⟨⟨_,hv⟩,unit_inverse (track_unit w h.path.hk h.path.hw s) _⟩

theorem Guided.resolved (h : Guided w hr N t M j a ε η A W)
    (he : η ≤ δ/128) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ∃ c, Gap (carried (track w A W s) (Bose.ground L H t N)) (Flow.ramp A W s) c η δ := by
  obtain ⟨c,hg⟩ := h.band hs
  exact ⟨c,h.initial.pos,he,h.width,ramp_self h.path.hk h.path.hw s,h.invariant hs,
    hg.relax le_rfl (by linarith [h.initial.pos])⟩

theorem Guided.charged (h : Guided w hr N t M j a ε η
    (boundedOp (hard L H t μ N)) W) (s : ℝ) :
    carried (track w (boundedOp (hard L H t μ N)) W s) (Bose.ground L H t N) ≤
      chargeSpace L H N := by
  let A := boundedOp (hard L H t μ N)
  let U := track w A W s
  have hc : Conserves U.toLinearMap :=
    (commute_charge U).mp (track_commutes w (self_charge L H)
      h.path.hk ((commute_charge A).mpr (spin_conserves _ _ _)) h.path.hw
      ((commute_charge W).mpr h.path.change.full.conserves) s)
  rintro _ ⟨v,rfl⟩
  exact hc.sector N _ (Bose.ground_sector L H N t v.property)
end

section
variable {L H N : ℕ} [NeZero L] [NeZero H] {K μ δ r M j a ε η s m b ρ : ℝ}
  {A B W : EndC L H} {T : Submodule ℂ (Space L H)} {x : Cell L H} {t : Twist}
  {hr : 0 < r} {w : Filtering.Window δ}

theorem Blind.charged_form (h : Blind T m ε) (ht : T ≤ chargeSpace L H N) (he : 0 ≤ ε)
    (ha : A ∈ spinSpace (sites (inside x m))) :
    BoundedBy (centeredPart T A) (ε*‖A‖) := by
  let W := T
  obtain ⟨B,hb,hs,hn,hd⟩ := symmetric_part ha
  have hh (v) (hv : v ∈ W) : Cooling.val B v = 2*Cooling.val A v :=
    hd N v (mem_sector.mp (ht hv))
  intro v
  have hp := W.starProjection_apply_mem v
  have hi := h x B hb hs _ hp
  rw [deviation_two hh hp,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hi
  rw [centeredPart_form]
  have hj := hi.trans (mul_le_mul (mul_le_mul_of_nonneg_left hn he)
    (pow_le_pow_left₀ (norm_nonneg _) (W.norm_starProjection_apply_le v) 2)
    (sq_nonneg _) (by positivity))
  unfold W at hj
  linarith only [hj]

theorem Blind.charged_norm (h : Blind T m ε) (ht : T ≤ chargeSpace L H N) (he : 0 ≤ ε)
    (ha : A ∈ spinSpace (sites (inside x m))) :
    ‖centeredPart T A‖ ≤ 2*ε*‖A‖ := by
  have hi := h.charged_form ht he ((spinSpace _).smul_mem Complex.I ha)
  rw [centeredPart_smul,norm_smul,Complex.norm_I,one_mul] at hi
  rw [mul_assoc]
  exact (h.charged_form ht he ha).norm_le hi (by positivity)
end

end FCI.Bose.Spin
