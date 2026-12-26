module

public import FCI.Bose.Cert.Input

/-!
# All nonzero symmetric exchange margins and the cost of the integer rows
-/

@[expose] public section
namespace FCI.EvenCert
open FCI.Cert

def legal (rows : List Row) : Bool :=
  rows.length == 12 && rows.all (fun r => r.t ≤ 5 &&
    decide ((r.blocks.map (·.i)).Pairwise (· < ·)) &&
    r.blocks.all (fun b => b.i ≤ 6 &&
      decide ((b.entries.map Prod.fst).Pairwise (· < ·)) &&
      b.entries.all (fun x => x.1 ≤ 5 && x.1 ≤ r.t + b.i && r.t + b.i - x.1 ≤ 6)))

def margin (rows : List Row) (z : Nat) : Int :=
  let target := (if z%2 = 0 then (3:Int) else -3) * (threeDen / 2^z)
  target - total (fun r : Row =>
    total (fun b : Block =>
      let T := r.t + b.i
      if z ≤ T then
        let x := total (fun a : Nat × Int => a.2 * I₃ z T a.1) b.entries
        let y := r.ell * fact b.i * I₃ z T r.t
        let scale := 2^(17+r.t-z) * fact r.t * (fact 9 / fact b.i) *
          (fact 17 / (fact z * fact (T-z))) * 3^(17-T)
        x * (x+2*y) * scale
      else 0) r.blocks) rows

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem valid : legal rows = true := by decide +kernel

theorem price : 1000 * etaNum rows < (601 : Int) * (den^2 : Nat) := by decide +kernel

theorem three_margins :
    ∀ z ∈ ([0,2,3,4,5,6,7,8,9,10,11] : List Nat),
      10^12 * margin rows z ≥ (2724693 : Int) * threeDen := by
  decide +kernel

end FCI.EvenCert
