module

public import FCI.Bose.Spin.Station
public import FCI.DarkReadout

/-!
# Exact sector compression after the capped evolution
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Spin
open Box Fock Screen Cooling Bridge
variable {L H N n : ℕ} [NeZero L] [NeZero H] {t : Twist} {x : Cell L H}
    {l m ν M b : ℝ} {d : ℤ} {A : EndC L H} {X : Relax.Action L H}
    {V : Submodule ℂ (Space L H)} {q : ℕ}
open Canonical (spinCost spinCost_zero)
variable {ψ : Space L H}
open Cap (design)
open Relax (flow Filt Chamber rates)
variable {Y : Cell L H → EndC L H} {F : Cell L H → Relax.Action L H}

variable {p : Station L H}

theorem cost_dark (hv : ψ ∈ Bose.ground L H t n) : spinCost t ψ = 0 := by
  have h : Bose.Dark t n ψ := hv
  exact spinCost_zero.mpr ⟨h.low,h.pair⟩

theorem Station.pinned (p : Station L H) (h : spinCost p.t ψ = 0) (A : EndC L H) :
    Bridge.put _ (p.terminal A ψ) = p.actual.terminal (encode A) (Bridge.put _ ψ) ∧
    spinCost p.t (p.terminal A ψ) = 0 := by
  have hw := p.gap.terminal_dark (p.dark h) (encode A)
  rw [Station.actual,Relax.rate_eq,Filt.stationary_iff] at hw
  obtain ⟨w,he,hw⟩ := hw
  change Bridge.put _ w = p.actual.terminal (encode A) (Bridge.put _ ψ) at he
  rw [Station.terminal,read_apply,← he,get_put]
  exact ⟨rfl,hw⟩

open Box.Mesh (readout readout_inner)
theorem terminal_readout (h : p.t = t) (ha : Conserves A.toLinearMap) (v : Bose.ground L H t n) :
    p.terminal A v.val = (readout (Bose.ground L H t n) A v).val := by
  subst t
  let y := readout (Bose.ground L H p.t n) A v
  let z := p.terminal A v.val - y.val
  have hd := cost_dark v.property
  obtain ⟨_,he⟩ := p.pinned hd A
  have hz : p.actual.rate (Bridge.put _ z) = 0 := by
    rw [show z = _ - _ from rfl,map_sub,map_sub,p.dark he,p.dark (cost_dark y.property),sub_zero]
  have hc : spinCost p.t z = 0 := by
    rw [← p.rate_val,Station.rate,val_read,Cooling.val,hz,inner_zero_right,Complex.zero_re]
  let w : Bose.ground L H p.t n := ⟨slice n z,ground_slice hc n⟩
  have hs {u : Space L H} (hu : Sector n u) : ⟪z,u⟫_ℂ = ⟪w.val,u⟫_ℂ := by
    change _ = ⟪mask (· = n) z,u⟫_ℂ
    rw [mask_symm,hu.mask_eq]
  have hv := (show Bose.Dark p.t n v.val from v.property).sector
  have hy := (show Bose.Dark p.t n y.val from y.property).sector
  have hv' : Sector n (A v.val) := mem_sector.mp (ha.sector n _ (mem_sector.mpr hv))
  have hi : ⟪z,p.terminal A v.val⟫_ℂ = ⟪z,A v.val⟫_ℂ := by
    rw [Station.terminal,read_inner,p.gap.dark_inner (p.dark hd) hz,← read_inner,read_encode]
  apply sub_eq_zero.mp
  change z = 0
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  change ⟪z,p.terminal A v.val - y.val⟫_ℂ = 0
  rw [inner_sub_right,hi,hs hv',hs hy,readout_inner w v A,sub_self]

theorem terminal_project (h : p.t = t)
    (ha : Conserves A.toLinearMap) (hv : ψ ∈ Bose.ground L H t n) :
    p.terminal A ψ = (Bose.ground L H t n).starProjection (A ψ) := by
  rw [Submodule.starProjection_apply]
  exact terminal_readout h ha (⟨ψ,hv⟩ : Bose.ground L H t n)

end FCI.Bose.Spin
