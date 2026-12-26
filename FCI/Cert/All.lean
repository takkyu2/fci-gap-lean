module

public import FCI.Cert.Sound
public import FCI.Cert.D1
public import FCI.Cert.D2
public import FCI.Cert.D3
public import FCI.Cert.D4
public import FCI.Cert.D5
public import FCI.Cert.D6
public import FCI.Cert.D7
public import FCI.Cert.D8
public import FCI.Cert.D9
public import FCI.Cert.D10
public import FCI.Cert.D11
public import FCI.Cert.D12
public import FCI.Cert.D13
public import FCI.Cert.D14
public import FCI.Cert.D15
public import FCI.Cert.D16
public import FCI.Cert.D17
public import FCI.Cert.D18
public import FCI.Cert.D19
public import FCI.Cert.D20
public import FCI.Cert.D21
public import FCI.Cert.D22
public import FCI.Cert.D23
public import FCI.Cert.D24
public import FCI.Cert.D25
public import FCI.Cert.D26
import Mathlib.Tactic.IntervalCases

public section
namespace FCI.Cert

/-- No missing degree between the odd relative modes and the cutoff. -/
theorem all_four {d : Nat} (hl : 1 ≤ d) (hu : d ≤ 26) : nonnegative d := by
  interval_cases d
  · exact sound checked1
  · exact sound checked2
  · exact sound checked3
  · exact sound checked4
  · exact sound checked5
  · exact sound checked6
  · exact sound checked7
  · exact sound checked8
  · exact sound checked9
  · exact sound checked10
  · exact sound checked11
  · exact sound checked12
  · exact sound checked13
  · exact sound checked14
  · exact sound checked15
  · exact sound checked16
  · exact sound checked17
  · exact sound checked18
  · exact sound checked19
  · exact sound checked20
  · exact sound checked21
  · exact sound checked22
  · exact sound checked23
  · exact sound checked24
  · exact sound checked25
  · exact sound checked26

end FCI.Cert
