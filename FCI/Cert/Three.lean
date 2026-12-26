module

public import FCI.Cert.Input

public section
namespace FCI.Cert

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem valid : legal rows = true := by decide +kernel

theorem price : 1000000 * etaNum rows < (890020 : Int) * (den^2 : Nat) := by
  decide +kernel

theorem car_price : contractionNum rows < (161 : Int) * contractionDen := by
  decide +kernel

theorem three_margins :
    ∀ z ∈ ([2,4,5,6,7,8,9,10,11,12,13,14,15,16,17] : List Nat),
      10^12 * margin rows z ≥ (1943696 : Int) * threeDen := by
  decide +kernel

end FCI.Cert
