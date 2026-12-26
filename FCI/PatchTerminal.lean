module

public import FCI.PatchSector

/-!
# A comparison with a residual error, charge cost, and a positive guard term
-/

@[expose] public section
noncomputable section
open Real Finset
open scoped Fin.CommRing
namespace FCI.Box.Patch
open _root_.FCI.Frame Cooling Fock Screen Harmonic


variable {D J n : ℕ} [NeZero D] {t : Twist}
    {b : Pulse (Space D D)} {P : LocalRates} {m z a M R δ c C μ : ℝ}
    {A B Z : EndC D D} {v : Space D D} {I : Type} [Fintype I]

def SectorRead (t : Twist) (J : ℕ) (A Z : EndC D D) (δ M : ℝ) :=
  ∀ n ≤ J, ∀ v ∈ ground D D t n, ‖v‖ = 1 →
    |deviation (ground D D t J) v A| ≤ δ + M*((J-(n:ℝ)) + Cooling.val Z v)

theorem SectorRead.terminal (h : SectorRead t J A Z δ M) (hb : Cooled b t J μ c C)
    (ha : Conserves A.toLinearMap) (he : Conserves Z.toLinearMap)
    {w : I → Space D D} (hw : ∑ i, ‖w i‖^2 = 1) :
    |finalValue w b A - thirdMean (ground D D t J) A| ≤
      δ + M*(finalValue w b (costOp D D J) + finalValue w b Z) := by
  let k := thirdMean (ground D D t J) A
  let U : EndC D D := A - (k:ℂ) • 1
  let T : EndC D D := (δ:ℂ) • 1 + (M:ℂ) • (costOp D D J + Z)
  have hk : OnUnits t J U T := by
    intro n hn v hv h1
    have hs : ZeroMode t n v := hv
    have hh := h n hn v hv h1
    rw [deviation,sub_apply,smul_apply,h1,one_pow,one_smul] at hh
    rw [show U = A - (k:ℂ) • 1 from rfl,val_sub,val_smul,val_one,h1,one_pow,mul_one]
    unfold T
    rw [val_add,val_smul,val_one,h1,one_pow,mul_one,val_smul,val_add,costOp_val,
      signed_sector J hs.sector,h1,one_pow,mul_one]
    exact hh
  have hi : Conserves (1:EndC D D).toLinearMap := fun _ => rfl
  have hu : Conserves U.toLinearMap := ha.sub (hi.smul _)
  have ht : Conserves T.toLinearMap := (hi.smul _).add (((debt_conserves D D J).add he).smul _)
  have hf := hk.final hb hu ht w
  have hd (v : Space D D) : b.limit U v = b.limit A v - k*‖v‖^2 := by
    rw [show U = A - (k:ℂ) • 1 from rfl,sub_eq_add_neg,hb.gap.add,hb.gap.neg,hb.gap.scale,
      hb.gap.mass,sub_eq_add_neg]
  simp only [finalValue,hd,T,hb.gap.add,hb.gap.scale,hb.gap.mass,sum_sub_distrib,
    sum_add_distrib,← mul_sum,hw,mul_one] at hf
  exact hf

end FCI.Box.Patch
