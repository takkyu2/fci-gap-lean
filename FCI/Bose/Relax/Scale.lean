module

public import FCI.Bose.Loss.Cooling

/-!
# Taking the quadrature weights out of the jump operators
-/

@[expose] public section
noncomputable section
open Real Finset Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace FCI.Bose.Relax
open Canonical Cap Loss Box Cooling
variable {L H : ℕ} [NeZero L] [NeZero H] {t : Twist}

abbrev capacity := design.depth
abbrev Room (ι : Type) [Fintype ι] := Ket ι capacity
abbrev MapAt (ι : Type) [Fintype ι] := Act ι capacity
abbrev Bounded (ι : Type) [Fintype ι] [DecidableEq ι] := Obs (Room ι)
abbrev Chamber (L H : ℕ) := design.space L H
abbrev Action (L H : ℕ) := Obs (Chamber L H)
abbrev Filt := screen design

abbrev toObs {ι : Type} [Fintype ι] [DecidableEq ι] (A : MapAt ι) : Bounded ι :=
  LinearMap.toContinuousLinearMap A

def unscaled (z : design.Index L H t) : MapAt (SiteId L H) := by
  let G := design.net L H t
  exact Sum.elim (Sum.elim (fun z : G.Node =>
    hitAt L H capacity t ((G.rule z.1).point z.2)) (fun i => mode capacity (upper L H t i)))
    (fun i => mark capacity i (gate design.a)) z

def factor (z : design.Index L H t) : ℂ := by
  let G := design.net L H t
  exact Sum.elim (Sum.elim (fun z : G.Node => (G.rule z.1).amp z.2) (fun _ => 1)) (fun _ => 1) z

omit [NeZero L] [NeZero H] in
theorem factor_sq (z : design.Index L H t) : ‖factor z‖^2 = GridWeight (design.net L H t) z := by
  rcases z with (z|i)|i <;> simp [factor,GridWeight,Rule.amp_sq]

omit [NeZero L] [NeZero H] in
theorem factor_hit (z : design.Index L H t) :
    design.jump L H t z = factor z • unscaled z := by
  rcases z with (z|i)|i <;>
    simp [Design.jump,joint,Grid.all,Grid.pairs,Rule.word,detect_scale,detect_two,detect_one,
      factor,unscaled,hitAt]

def raw (z : Filt.Idx L H t) : MapAt (SiteId L H) :=
  ((Filt.wash ((design.net L H t).center z.1)).op z.2).comp (unscaled z.1)

def flow (L H : ℕ) [NeZero L] [NeZero H] (t : Twist) : Pulse (Chamber L H) where
  I := Filt.Idx L H t
  finite := inferInstanceAs (Fintype (Filt.Idx L H t))
  a z := GridWeight (design.net L H t) z.1
  pos z := Loss.weight_nn _ z.1
  op z := toObs (raw z)

theorem factor_raw (z : Filt.Idx L H t) (v : Chamber L H) :
    Filt.composed z v = factor z.1 • raw z v := by
  rw [Buffer.composed,LinearMap.comp_apply,factor_hit,LinearMap.smul_apply,map_smul]
  rfl

end FCI.Bose.Relax
