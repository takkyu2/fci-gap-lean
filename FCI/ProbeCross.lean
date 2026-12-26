module

public import FCI.ProbeWindow

/-!
# A cross-twist matrix element from the cooling derivative
-/

@[expose] public section
noncomputable section
open Real
open scoped InnerProductSpace
namespace FCI.Box.Mesh
open Screen Fock Cooling

variable {L H n : ℕ} [NeZero L] [NeZero H] {x : Cell L H} {P : LocalRates}
  {m ε c : ℝ} {p : Pulse (Space L H)} {A : EndC L H} {t s : Twist}

def CrossTest (V W : Submodule ℂ (Space L H)) (A : EndC L H) (δ : ℝ) :=
  ∀ (u : V) (v : W), ‖u.val‖ ≤ 1 → ‖v.val‖ ≤ 1 →
    ‖⟪v.val,A u.val⟫_ℂ - ⟪v.val,(readout V A u).val⟫_ℂ‖ ≤ δ

def NearDark (j : JumpTerms p P.r P.M P.W) (x : Cell L H) (m ε : ℝ)
    (W : Submodule ℂ (Space L H)) :=
  ∀ (v : W), ‖v.val‖ ≤ 1 → ∀ i, sep x (j.center i) ≤ P.reach*m+m →
    ‖p.op i v.val‖ ≤ P.M*ε

theorem Test.cross (h : Test x m A) (b : MixingData p P.r₀ P.D P.C)
    (hr : Relaxation p t (1/400) c) (j : JumpTerms p P.r P.M P.W)
    (he : P.leak*m^2*timeFactor m ≤ ε) (hh : exp (-P.r*m) ≤ ε)
    (hd : NearDark j x m ε (ground L H s n)) :
    CrossTest (ground L H t n) (ground L H s n) A
      (Pulse.drift m (L*(H:ℝ)*P.W) P.M ε) := by
  intro u v hu hv
  rw [← terminal_readout hr b.gap h.localOp.conserves]
  have hm := zero_le_one.trans h.size
  have hmn := mixCost_nn P.r₀ P.D P.ceiling
  have hen := edgeFactor_nn P.r₀
  have htn := timeFactor_pos m
  rw [LocalRates.leak,add_mul,add_mul] at he
  refine Pulse.probe_drift (dark hr u) hu hv h.norm hm
    (fun i => (j.terms i).norm j.pos.le) j.total
    ((h.mix b).trans ((le_add_of_nonneg_left (by positivity)).trans he)) ?_
  intro r hr'
  obtain ⟨B,hb,hb',hB⟩ := h.localize b hr'
  exact ⟨B,hb',hB.trans ((le_add_of_nonneg_right (by positivity)).trans he),
    j.probe hh (hd _ hv) hb⟩

end FCI.Box.Mesh
