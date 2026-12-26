module

import Lean
import Lake.Check.Compare
import all Lake.Check.Axioms

/-!
# Local interface check using the Lake comparison functions

Adapted under Apache-2.0 from formalizations/bh_unit_bec/scripts/Interface.lean
at feynman 7a9ee52bee8028d0fa2bca01862c8760ab9b7156. Changes here cover FCI,
its model, the declared imports and the project inventory.

This developer diagnostic uses the constant maps of the two independently
built modules before serialization. It must only read local builds whose
origin is known. The official comparison instead reads untrusted exports
and rechecks proofs with the kernels. This file is never imported by a proof.
-/

open Lean

private structure Targets where
  challenge_module : String
  solution_module : String
  theorem_names : Array String
  permitted_axioms : Array String
  definition_names : Option (Array String) := none
  deriving FromJson

/-- Kernel constants requested by the v4.36.0 comparison driver. -/
private def primitives : Array Name :=
  #[``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.pow, ``Nat.gcd, ``Nat.div,
    ``Nat.mod, ``Nat.beq, ``Nat.ble, ``Nat.land, ``Nat.lor, ``Nat.xor,
    ``Nat.shiftLeft, ``Nat.shiftRight, ``String.ofList, ``Char.ofNat,
    ``List, ``eagerReduce, ``Nat, ``String, ``String.mk, ``Char,
    ``optParam, ``autoParam, ``semiOutParam, ``outParam]

/-- Initialize each environment only with its declared imports. Each side loads its own project
modules and gets a separate full environment, including all proof bodies. -/
private def declarations (base : ImportState) (n : String) :
    IO (LeanExport.ExportedEnv × Array Name × Array Name) := do
  let imports : Array Import := #[{module := n.toName}]
  let (_, state) ← (importModulesCore imports).run base
  let env ← finalizeImport state imports {} (leakEnv := false) (loadExts := false)
  let mut modules := #[]
  let mut locals := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if mod == `Solution || mod == `Challenge || (`FCI).isPrefixOf mod then
      unless data.isModule do throw (IO.userError s!"Missing module header in {mod}")
      modules := modules.push mod
      locals := locals ++ data.constNames
  return ({ constMap := env.constants.map₁, constOrder := #[] }, modules, locals)

/-- Traverse every logical declaration, including private proofs, auxiliary
lemmas, constructors and recursors. The compiler also emits partial runtime
copies of recursive definitions and the Scan constructor tag reader.
Account for these separately, require a
safe counterpart and reject any dependency on a runtime copy. -/
private def auditAll (label : String) (env : LeanExport.ExportedEnv) (locals allowed : Array Name) : IO Unit := do
  let mut proofs := 0
  let mut models := 0
  let mut roots := #[]
  let mut runtime := #[]
  for n in locals do
    let some ci := env.constMap[n]? | throw (IO.userError s!"Missing declaration {n}")
    if ci.isPartial || ci.isUnsafe then
      let .str base suffix := n | throw (IO.userError s!"Unexpected unsafe declaration {n}")
      if n == `FCI.Scan.ctorIdx._impl then
        let .defnInfo d := ci | throw (IO.userError "Expected Scan runtime definition")
        unless d.value.getLambdaBody.isAppOf `getObjTagNat do
          throw (IO.userError "Unexpected Scan tag reader")
      else unless suffix == "_unsafe_rec" do
        throw (IO.userError s!"Unexpected unsafe declaration {n}")
      let some (.defnInfo safeDef) := env.constMap[base]?
        | throw (IO.userError s!"Missing kernel definition for {n}")
      unless safeDef.safety == .safe do throw (IO.userError s!"Unsafe base of {n}")
      if n == `FCI.Scan.ctorIdx._impl && ci.type != safeDef.type then
        throw (IO.userError "Scan tag type mismatch")
      runtime := runtime.push n
      continue
    roots := roots.push n
    match ci with
    | .thmInfo _ => proofs := proofs + 1
    | .defnInfo _ => models := models + 1
    | .axiomInfo _ | .quotInfo _ => throw (IO.userError s!"Unexpected primitive {n}")
    | _ => pure ()
  if label == "Solution" && proofs == 0 then throw (IO.userError "No project proofs found")
  let ctx : Lake.Check.Axioms.Context := { solution := env, legalAxioms := Std.HashSet.ofArray allowed }
  let (_, checked) ← IO.ofExcept <|
    (Lake.Check.Axioms.loop.run ctx).run { worklist := roots, checked := {} }
  for n in checked.checked do
    let some ci := env.constMap[n]? | throw (IO.userError s!"Missing dependency {n}")
    if ci.isPartial || ci.isUnsafe then
      throw (IO.userError s!"Implementation dependency of a logical declaration {n}")
  for n in runtime do
    if checked.checked.contains n then throw (IO.userError s!"Reached runtime implementation {n}")
  IO.println s!"{label} runtime copies outside the logical closure: {runtime}"
  IO.println s!"{label} checked all {roots.size} logical declarations, including {proofs} theorems and {models} definitions."

public def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let [path, inventory] := args | throw (IO.userError "Expected config and module inventory")
  let obj ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let cfg : Targets ← IO.ofExcept (fromJson? obj)
  let names := cfg.theorem_names.map String.toName
  let permitted := cfg.permitted_axioms.map String.toName
  let defs := (cfg.definition_names.getD #[]).map String.toName
  let (challenge, solution) ← withImporting do
    let (_, base) ← (importModulesCore #[]).run
    let challenge ← declarations base cfg.challenge_module
    let solution ← declarations base cfg.solution_module
    pure (challenge, solution)
  let (challenge, challengeMods, challengeLocals) := challenge
  let (solution, solutionMods, locals) := solution
  let expected := (← IO.FS.lines inventory).map String.toName
  unless challengeMods == #[`Challenge] do throw (IO.userError "Challenge imports project code")
  unless solutionMods.qsort Name.quickLt == expected.qsort Name.quickLt do
    throw (IO.userError "Unexpected solution import closure")
  IO.println s!"Checked module inventory for all {expected.size} solution modules."
  auditAll "Solution" solution locals permitted
  for n in names do
    let some (.thmInfo question) := challenge.constMap[n]?
      | throw (IO.userError s!"No independent statement for {n}")
    let body := question.value.getLambdaBody
    unless body.isSorry && !body.isSyntheticSorry do
      throw (IO.userError s!"Expected one statement slot at {n}")
    let some (.thmInfo answer) := solution.constMap[n]?
      | throw (IO.userError s!"Missing proof of {n}")
    unless question.toConstantVal == answer.toConstantVal do
      throw (IO.userError s!"Theorem types differ at {n}")
  IO.println s!"Exact theorem types agree for all {names.size} statement slots."
  auditAll "Challenge model" challenge (challengeLocals.filter (fun n => !names.contains n)) permitted
  let model : Array Name := #[`FCI.p₁, `FCI.Cert.Block, `FCI.Cert.Row, `FCI.Cert.den,
    `FCI.Cert.fact, `FCI.Cert.binom, `FCI.Cert.isum, `FCI.Cert.total,
    `FCI.Cert.I₃, `FCI.Cert.diff, `FCI.Cert.fastDiff, `FCI.Cert.K₄,
    `FCI.Cert.pair, `FCI.Cert.legal, `FCI.Cert.etaNum, `FCI.Cert.contractionDen,
    `FCI.Cert.contractionNum, `FCI.Cert.threeDen, `FCI.Cert.margin, `FCI.Cert.Table,
    `FCI.Cert.dim, `FCI.Cert.vector, `FCI.Cert.scaledTerm, `FCI.Cert.pairs,
    `FCI.Cert.scaledC, `FCI.Cert.cDen, `FCI.Cert.scaledU, `FCI.Cert.four,
    `FCI.Cert.wedgeTerm, `FCI.Cert.contact, `FCI.Cert.form, `FCI.Cert.space,
    `FCI.Fock.State, `FCI.Fock.Op, `FCI.Fock.Orb, `FCI.Fock.Hopping,
    `FCI.Fock.key, `FCI.Fock.phase, `FCI.Fock.ann, `FCI.Fock.create,
    `FCI.Fock.occ, `FCI.Fock.dΓ, `FCI.Fock.charge, `FCI.Fock.sectorSpace,
    `FCI.Fock.Conserves, `FCI.Fock.repulsion, `FCI.Fock.bare, `FCI.Fock.physical,
    `FCI.Frame.Site, `FCI.Frame.Two, `FCI.Frame.g, `FCI.Frame.a,
    `FCI.Frame.Z, `FCI.Frame.q, `FCI.Frame.m, `FCI.Frame.parity,
    `FCI.Frame.coefficient, `FCI.Frame.term, `FCI.Frame.F, `FCI.Frame.phase,
    `FCI.Frame.orb, `FCI.Frame.slope, `FCI.Frame.expo, `FCI.Frame.wave,
    `FCI.Frame.part, `FCI.Frame.gradient, `FCI.Frame.theta, `FCI.Frame.G,
    `FCI.Frame.c, `FCI.Frame.scaled, `FCI.Frame.P, `FCI.Frame.dispersion,
    `FCI.Frame.h, `FCI.Level.compress, `FCI.Level.form, `FCI.Level.Small,
    `FCI.Level.Cluster, `FCI.Box.Cell, `FCI.Box.Twist, `FCI.Box.Space,
    `FCI.Box.chargeSpace, `FCI.Box.cis, `FCI.Box.freq, `FCI.Box.loc,
    `FCI.Box.chi, `FCI.Box.scale, `FCI.Box.U, `FCI.Box.blocks,
    `FCI.Box.fibre, `FCI.Box.fold, `FCI.Box.hopping, `FCI.Box.parent,
    `FCI.Box.turnX, `FCI.Box.turnY, `FCI.Box.Config, `FCI.Box.Family,
    `FCI.Box.matrixOf, `FCI.Berry.Smooth, `FCI.Berry.D, `FCI.Berry.dx,
    `FCI.Berry.dy, `FCI.Berry.cell, `FCI.Berry.avg, `FCI.Berry.curvature,
    `FCI.Berry.chern, `FCI.Berry.equalHall, `FCI.Berry.current, `FCI.Berry.reduced,
    `FCI.Berry.response, `FCI.Berry.kubo, `FCI.Berry.equalKubo, `FCI.Berry.shift,
    `FCI.Berry.switchedPart, `FCI.Berry.change, `FCI.Berry.switchedHall, `FCI.Box.GroundTriple,
    `FCI.Harmonic.radius, `FCI.Harmonic.weight, `FCI.Harmonic.cost, `FCI.Harmonic.ball,
    `FCI.Harmonic.hop, `FCI.Harmonic.cut, `FCI.Harmonic.outside, `FCI.Harmonic.weightedTail,
    `FCI.Box.truncated, `FCI.Box.errorScale, `FCI.Box.cutPath, `FCI.Box.Operators,
    `FCI.Box.Allowed, `FCI.Box.SplitTriple, `FCI.Berry.inBasis, `FCI.Berry.occupied,
    `FCI.Berry.antisym, `FCI.Berry.rateSum, `FCI.Berry.rateHall,
    `FCI.frameFloor, `FCI.Frame.width, `FCI.Frame.height, `FCI.Frame.tile, `FCI.Fock.mode,
    `FCI.Fock.deficit, `FCI.Fock.pairScale, `FCI.Fock.sample, `FCI.Fock.samples, `FCI.Box.lower,
    `FCI.Box.Low, `FCI.Box.unscaled, `FCI.Box.row, `FCI.Box.continuousSample,
    `FCI.Level.FirstFour, `FCI.Box.LocalChange, `FCI.Box.OccupiedTriple,
    `FCI.Box.axisJump, `FCI.Box.seamUnit, `FCI.Box.TwistedChange, `FCI.Box.tripletHall,
    `FCI.Switch.laplace, `FCI.Switch.response,
    `FCI.Bose.lower, `FCI.Bose.raise, `FCI.Bose.hop, `FCI.Bose.spinHamiltonian,
    `FCI.Bose.wide, `FCI.Bose.point, `FCI.Bose.pos, `FCI.Bose.subsite,
    `FCI.Bose.gaussian, `FCI.Bose.blochTerm, `FCI.Bose.atom, `FCI.Bose.periodize,
    `FCI.Bose.weightAt, `FCI.Bose.gram, `FCI.Bose.normalizer, `FCI.Bose.band,
    `FCI.Bose.spread, `FCI.Bose.kinetic, `FCI.Bose.kin, `FCI.Bose.hard,
    `FCI.Bose.PairCluster, `FCI.Bose.GroundPair, `FCI.Bose.equalKubo,
    `FCI.Cooling.Obs, `FCI.Fock.BOp, `FCI.Box.EndC, `FCI.Box.boundedOp,
    `FCI.Bose.equalHall, `FCI.Bose.Short.edge, `FCI.Bose.Short.symbol, `FCI.Bose.Short.truncated,
    `FCI.Bose.Short.filledTwo, `FCI.Bose.Short.pairSum, `FCI.Bose.Short.pairRate,
    `FCI.Bose.Short.OccupiedPair, `FCI.Bose.Spin.FirstThree, `FCI.Bose.Spin.BallPerturbation,
    `FCI.Bose.Spin.Response.algebraAt, `FCI.Bose.Spin.Response.ThreadedChange,
    `FCI.Bose.Spin.Response.doubletHall]
  for n in model do
    if challenge.constMap[n]? != solution.constMap[n]? then
      IO.println s!"Different declarations at {n}"
      if let some (.defnInfo c) := challenge.constMap[n]? then
        if let some (.defnInfo s) := solution.constMap[n]? then
          let xs := c.value.getUsedConstants
          let ys := s.value.getUsedConstants
          IO.println s!"type match {c.type == s.type}, body match {c.value == s.value}"
          IO.println s!"Challenge only: {xs.filter fun x => !ys.contains x}"
          IO.println s!"Solution only: {ys.filter fun y => !xs.contains y}"
  IO.ofExcept (Lake.Check.compareAt challenge solution permitted #[] (primitives ++ model))
  IO.println s!"All {model.size} named model declarations agree."
  IO.println "Local interface diagnostic only. No export or kernel replay."
  IO.ofExcept (Lake.Check.compareAt challenge solution (names ++ permitted) defs primitives)
  IO.ofExcept (Lake.Check.checkAxioms solution names defs permitted)
  IO.println s!"{path} declarations and dependencies match for {names.size} targets"
