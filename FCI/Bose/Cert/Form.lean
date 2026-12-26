module

public import FCI.Bose.Cert.Input
public import FCI.Cert.Four

/-!
# Symmetric four-particle form with the sign of the crossed creation labels
-/

@[expose] public section
namespace FCI.EvenCert
open FCI.Cert

def dim (d : Nat) := d/2 + 1

def vector (d T h t : Nat) (b : Block) : Int :=
  total (fun a : Nat × Int => a.2 * K₄ d T (2*h) a.1 (t+b.i-a.1)) b.entries

def scaledTerm (d h g t : Nat) (u v : Block) : Int :=
  let T := t + u.i + v.i
  if d ≤ T then
    let weight := 2^(1+t+2*(26-T)) * fact t * (fact 26 / fact (T-d))
    vector d T h t u * vector d T g t v * weight
  else 0

def scaledC (w : List Row) (d h g : Nat) : Int :=
  total (fun p : Nat × Block × Block =>
    scaledTerm d h g p.1 p.2.1 p.2.2) (pairs w d)

def scaledU (d h : Nat) : Nat := 2^(2*h) * binom d (2*h)

def four (w : List Row) (d : Nat) : Table := fun h g =>
  let a := scaledU d h
  let b := scaledU d g
  let diag : Nat := if h = g then
     (if h = 0 then 32001 else 1) * (cDen / 20000) * fact d * a
    else 0
  (diag : Int) - scaledC w d h g * a * b

/-- The derivative at a triple coincidence and the value at two pairs.
The first row is the normal derivative 2∂A - ∂B at A=B. -/
def slope (d h : Nat) : Int :=
  (2*(d:Int) - 6*(h:Int)) * scaledU d h

def parityRow (d h : Nat) : Int := if h = 0 then (d%2 : Nat) else 0

def nulls (d : Nat) : List (List Int) :=
  [(List.range (dim d)).map (slope d), (List.range (dim d)).map (parityRow d)]

def checked (d c : Nat) (G : List (List Int)) : Bool :=
  diagCheck (dim d) (rest (four rows d) ⟨c,nulls d,G⟩)

end FCI.EvenCert
