module

public import FCI.Cert.Three
public import FCI.Cert.Coefficients
public import FCI.Cert.All
public import FCI.DC
public import FCI.Endpoint
public import FCI.ChargeTransfer
public import FCI.Supply
public import FCI.SensorGain
public import FCI.SignedControl
public import FCI.Uniform
public import FCI.HoleRank
public import FCI.Cooling
public import FCI.CoolingTransfer
public import FCI.LightCone
public import FCI.LocalPieces
public import FCI.BathCone
public import FCI.UniformMixing
public import FCI.FormComparison
public import FCI.KernelRelative
public import FCI.Relative
public import FCI.UniformLocal
public import FCI.MeshProof
public import FCI.ScalarShift
public import FCI.ProbeCross
public import FCI.ShieldTest
public import FCI.GridLimit
public import FCI.Indistinguishable
public import FCI.ParentBlind
public import FCI.BoostTail
public import FCI.SignalSelection
public import FCI.LabelledCost
public import FCI.UniformSignals
public import FCI.TimeFilter
public import FCI.SpectralFilter
public import FCI.Ramp
public import FCI.ExtendPath
public import FCI.CarriedBand
public import FCI.RadiusDecay
public import FCI.OrderRadius
public import FCI.DressedLocal
public import FCI.ReadPath
public import FCI.IslandLevels
public import FCI.FixedCounting
public import FCI.MetricGap
public import FCI.RootBudget
public import FCI.MetricCost
public import FCI.MetricLink
public import FCI.SignalShift
public import FCI.RateSymbol
public import FCI.MotionFloor
public import FCI.MotionEndpoint
public import FCI.MotionBulk
public import FCI.MotionCone
public import FCI.PatchTest
public import FCI.PatchPhysical
public import FCI.Packing
public import FCI.RouteLetters
public import FCI.SparseAlternative
public import FCI.SampleCooling
public import FCI.Replace
public import FCI.PatchBudget
public import FCI.PatchCount
public import FCI.GuardWalk
public import FCI.LaneSend
public import FCI.GuardValue
public import FCI.DenseDemand
public import FCI.ExponentialHall
public import FCI.FluxVariation
public import FCI.FluxControl
public import FCI.SeamDisk
public import FCI.SeamAgree
public import FCI.SeamChange
public import FCI.SeamExtend
public import FCI.SeamModel
public import FCI.PointwiseHall
public import FCI.ChargeResponse
public import FCI.SwitchRate
public import FCI.CurrentGrowth
public import FCI.SquareSamples
public import FCI.Bose.Parent
public import FCI.Bose.Capacity
public import FCI.Bose.Upper
public import FCI.Bose.Weyl
public import FCI.Bose.Doublet
public import FCI.Bose.Hall
public import FCI.Bose.Cert.Cost
public import FCI.Bose.Cert.Orders
public import FCI.Bose.Cert.Reserve
public import FCI.Bose.Canonical.Contact
public import FCI.Bose.Canonical.Winds
public import FCI.Bose.Canonical.Displacement
public import FCI.Bose.Canonical.Forbidden
public import FCI.Bose.Canonical.Upper
public import FCI.Bose.Canonical.Budget
public import FCI.Bose.Canonical.Reserve
public import FCI.Bose.Canonical.Fold
public import FCI.Bose.Canonical.SpinGap
public import FCI.Bose.Canonical.Localization
public import FCI.Bose.Pour.Errors
public import FCI.Bose.Pour.Earning
public import FCI.Bose.Pour.Supply
public import FCI.Bose.Pour.Score
public import FCI.Bose.UniformHall
public import FCI.Bose.Short.Path
public import FCI.Bose.Short.Log
public import FCI.Bose.Net.Obstruction
public import FCI.Bose.Net.Link
public import FCI.Bose.Net.Even
public import FCI.Bose.Spin.Remote
public import FCI.Bose.Spin.Average
public import FCI.Bose.Spin.Window
public import FCI.Bose.Spin.Blind
public import FCI.Bose.Spin.Physical
public import FCI.Bose.Cap.Crowding
public import FCI.Bose.Cap.Detector
public import FCI.Bose.Cap.Separated
public import FCI.Bose.Cap.Reduction
public import FCI.Bose.Cap.Split
public import FCI.Bose.Cap.Light
public import FCI.Bose.Cap.Uniform
public import FCI.Bose.Cap.Sampled
public import FCI.Bose.Loss.Insert
public import FCI.Bose.Loss.Removal
public import FCI.Bose.Loss.Cooling
public import FCI.Bose.Relax.FlowCone
public import FCI.Bose.Relax.LocalMixing
public import FCI.Bose.Relax.Absorb
public import FCI.Bose.Bridge.Encode
public import FCI.Bose.Spin.Relative
public import FCI.Bose.Spin.HoleRank
public import FCI.Bose.Spin.Demand
public import FCI.Bose.Spin.Labels
public import FCI.Bose.Spin.Sample
public import FCI.Bose.Spin.Inclusion
public import FCI.Bose.Spin.PatchCount
public import FCI.Bose.Arc.Gap
public import FCI.Bose.Arc.Quadratic
public import FCI.Bose.Arc.Control
public import FCI.Bose.Arc.Pairing
public import FCI.Bose.Arc.LiftOps
public import FCI.Bose.Arc.Tracks
public import FCI.Bose.Arc.Gauged
public import FCI.Bose.Arc.Common
public import FCI.Bose.Arc.HamFloor
public import FCI.Bose.Arc.RampCost
public import FCI.Bose.Arc.Crossing
public import FCI.Bose.Arc.Interior
public import FCI.Bose.Arc.Schedule
public import FCI.Bose.Spin.UniformForm
public import FCI.Bose.Spin.FixedGap
public import FCI.Bose.Spin.Narrow
public import FCI.Bose.Spin.FixedHall
public import FCI.Bose.Spin.Calibrate
public import FCI.Bose.Spin.Pointwise
public import FCI.Bose.Spin.Square
public import FCI.Cert.Retained
public import FCI.Tail
public import FCI.Conditioned
public import FCI.Density
public import FCI.Refill

@[expose] public section

namespace FCI.Cert

/-- The same eighteen amplitudes pay for all nonzero three-body modes under
the cutoff and every four-body contact sector through degree 26. The form is restricted
to the antisymmetric image, without any full-space positivity assumption. -/
theorem contact_certificate :
    ∃ w : List Row, legal w = true ∧
      1000000 * etaNum w < (890020 : Int) * (den^2 : Nat) ∧
      contractionNum w < (161 : Int) * contractionDen ∧
      (∀ z ∈ ([2,4,5,6,7,8,9,10,11,12,13,14,15,16,17] : List Nat),
        10^12 * margin w z ≥ (1943696 : Int) * threeDen) ∧
      (∀ a b p : Nat, a+b ≤ 26 → p ≤ a+b → fastDiff a b p = diff a b p) ∧
      ∀ d : Nat, 1 ≤ d → d ≤ 26 → ∀ x ∈ space d, 0 ≤ form (dim d) (four w d) x := by
  exact ⟨rows, valid, price, car_price, three_margins,
    fun _ _ _ => fastDiff_eq, fun _ hl hu => all_four hl hu⟩

end FCI.Cert
