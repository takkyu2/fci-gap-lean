module

public import FCI.MeanBlind
public import FCI.Indistinguishable
public import FCI.CarriedBand

/-!
# Passing a fixed contrast threshold through approximate transport
-/

@[expose] public section
noncomputable section
open Real Finset Module MeasureTheory Filter Topology
namespace FCI.Radius
open Cooling Box Screen Fock Flow Flow.Resolution

variable {L H : ℕ} [NeZero L] [NeZero H] {r V M N R D δ ν κ a b m ρ : ℝ}
    {x y : Cell L H} {A B K : EndC L H} {T : Submodule ℂ (Space L H)}


variable {U : EndC L H} {v : Space L H}

omit [NeZero L] [NeZero H] in
theorem unit_center (hv : v ∈ T) (hn : ‖v‖ = 1) (A : EndC L H) :
    |Cooling.val A v - thirdMean T A| ≤ ‖centeredPart T A‖ := by
  have he := val_bound (centeredPart T A) v
  rw [centeredPart_form,Submodule.starProjection_eq_self_iff.mpr hv,
    deviation,sub_apply,smul_apply,smul_eq_mul,hn,one_pow,mul_one,one_mul] at he
  exact he

theorem Coarse.transport (hu : U ∈ unitary (EndC L H))
    (hp : ∀ (x : Cell L H) (B : EndC L H), B ∈ carSpace (sites (inside x R)) →
      ‖centeredPart T B‖ ≤ (1/32:ℝ)*‖B‖)
    (h : ∀ (x : Cell L H) (A : EndC L H),
      Supported (sites (inside x m)) 0 A → ‖A‖ ≤ 1 →
      error (Supported.space (sites (inside x R)) 0) (Flow.pull U A) ≤ 1/32) :
    Coarse (carried U T) m := by
  intro x A ha hn
  obtain ⟨B,hb,he⟩ := nearest (Supported.space (sites (inside x R)) 0) (Flow.pull U A)
  have hh := h x A ha hn
  rw [he] at hh
  have hB : ‖B‖ ≤ 2 := by
    have hi := norm_le_norm_sub_add B (Flow.pull U A)
    rw [norm_sub_rev] at hi
    linarith only [hi,hh,pull_norm hu A,hn]
  have hl := (hp x B (Submodule.subset_span ⟨0,hb⟩)).trans
    (mul_le_mul_of_nonneg_left hB (by norm_num))
  have value (v : T) (hv : ‖U v.val‖ = 1) :
      |Cooling.val A (U v.val) - thirdMean T B| ≤ 1/8 := by
    rw [← pull_val]
    have hv' : ‖v.val‖ = 1 := (unit_vec hu _).symm.trans hv
    have he' := val_bound (Flow.pull U A - B) v.val
    rw [val_sub,hv',one_pow,mul_one] at he'
    have hi := unit_center v.property hv' B
    exact (abs_sub_le _ (Cooling.val B v.val) _).trans (by linarith)
  rintro _ ⟨v,rfl⟩ hv _ ⟨w,rfl⟩ hw
  change Cooling.val A (U v.val) - Cooling.val A (U w.val) ≤ _
  linarith only [(abs_le.mp (value v hv)).2,(abs_le.mp (value w hw)).1]

end FCI.Radius
