module

public import FCI.Cert.Sound

/-!
# Checking balanced digit extraction against the signed binomial formula
-/

@[expose] public section

namespace FCI.Cert

def diffTests (n : Nat) :=
  allN (n+1) fun a =>
    allN (n+1) fun p => fastDiff a (n-a) p == diff a (n-a) p

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem test_diff : allN 27 diffTests = true := by decide +kernel

theorem fastDiff_eq {a b p : Nat} (hn : a+b ≤ 26) (hp : p ≤ a+b) :
    fastDiff a b p = diff a b p := by
  have ha := of_allN test_diff (show a+b < 27 by omega)
  unfold diffTests at ha
  have hb := of_allN ha (show a < a+b+1 by omega)
  have h := of_allN hb (show p < a+b+1 by omega)
  rw [Nat.add_sub_cancel_left, beq_iff_eq] at h
  exact h

/-- The two signed power differences give the four-body coefficient. -/
theorem K₄_eq {d T r p j : Nat} (hd : r ≤ d) (ht : d ≤ T) (hT : T ≤ 26)
    (hj : p+j ≤ T) :
    K₄ d T r p j =
      if p+r ≤ T then diff (d-r) (T-d) p * diff r (T-r-p) j else 0 := by
  unfold K₄
  split
  · rw [fastDiff_eq (by omega) (by omega), fastDiff_eq (by omega) (by omega)]
  · rfl

end FCI.Cert
