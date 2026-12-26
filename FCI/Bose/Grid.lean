module

public import FCI.Bose.Moving
public import FCI.TwistGrid

/-!
# Exact periodicity of the wave function and hopping under a grid permutation
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped ContDiff InnerProductSpace ComplexConjugate
namespace FCI.Bose
open Fock
open _root_.FCI.Frame Box

variable {L H n : ℕ} {θ η : Twist} {k l : Cell L H}

theorem match_period (he : chi θ k = chi η l) (j : Fin 2) (w : ℂ) :
    periodize j (freq θ.1 k.1) (freq θ.2 k.2) w =
      periodize j (freq η.1 l.1) (freq η.2 l.2) w := by
  unfold periodize
  apply tsum_congr
  intro i
  rw [atom,atom,blochTerm,blochTerm,chi_phase,chi_phase,he]

theorem gram_match (he : chi θ k = chi η l) :
    gram (freq θ.1 k.1) (freq θ.2 k.2) = gram (freq η.1 l.1) (freq η.2 l.2) := by
  ext i j
  rw [gram_apply,gram_apply,match_period he]

theorem band_match (he : chi θ k = chi η l) : fibre θ band k = fibre η band l := by
  unfold fibre band normalizer
  rw [gram_match he]

theorem kin_match (he : chi θ k = chi η l) : fibre θ kinetic k = fibre η kinetic l := by
  have hh (z : Site) := (chi_cos θ k z).symm.trans
    ((congrArg Complex.re (congrFun he z)).trans (chi_cos η l z))
  have hx : cos (freq θ.1 k.1) = cos (freq η.1 l.1) := by simpa using hh (1,0)
  have hy : cos (freq θ.2 k.2) = cos (freq η.2 l.2) := by simpa using hh (0,1)
  have hp := band_match he
  unfold fibre at *
  rw [kinetic,kinetic,hp,spread,spread,hx,hy]

theorem kin_same (he : SameGrid L H θ η) :
    kin L H θ = kin L H η := he.fold_eq fun _ _ => kin_match

theorem plane_same (he : SameGrid L H θ η) :
    plane L H θ = plane L H η := he.fold_eq fun _ _ => band_match

theorem assay_same (hs : SameGrid L H θ η) :
    assay (L := L) (H := H) θ = assay η := by
  obtain ⟨e,he⟩ := hs
  funext p z
  unfold assay normalizer
  congr 1
  conv_rhs => rw [← Equiv.sum_comp e]
  exact sum_congr rfl fun k _ => by rw [he k,gram_match (he k),match_period (he k)]

theorem probe_same (hs : SameGrid L H θ η) :
    probe L H θ = probe L H η := by unfold probe; rw [assay_same hs]

theorem ground_same (hs : SameGrid L H θ η) (n : ℕ) :
    ground L H θ n = ground L H η n := by
  ext ψ
  change Dark θ n ψ ↔ Dark η n ψ
  constructor
  · intro h
    refine ⟨by rw [← plane_same hs]; exact h.low,h.sector,fun z => ?_⟩
    rw [diagonalPair,← probe_same hs]; exact h.pair z
  · intro h
    refine ⟨by rw [plane_same hs]; exact h.low,h.sector,fun z => ?_⟩
    rw [diagonalPair,probe_same hs]; exact h.pair z

theorem wave_same {θ η : Twist} (he : SameGrid L H θ η) (n : ℕ) :
    wave L H θ n = wave L H η n := by
  have hh (m : ℕ) (w : Points m) : measureRow L H θ m w = measureRow L H η m w := by
    induction m with
    | zero => rfl
    | succ m ih => rw [measureRow,measureRow,ih,probe_same he]
  rw [wave,wave,funext (hh n)]


end FCI.Bose
