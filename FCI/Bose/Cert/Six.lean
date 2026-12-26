module

public import FCI.Bose.Cert.Form

/-!
# The two collision relations on fully symmetrized monomials
-/

@[expose] public section
namespace FCI.EvenCert
open FCI.Cert

def product (d a b j h : Nat) : Int :=
  (binom (a+b) a : Int) * K₄ d d (2*h) (a+b) j

def six (d a b c e h : Nat) : Int :=
  product d a b c h + product d a c b h + product d a e b h +
  product d b c a h + product d b e a h + product d c e a h

def onImage (d : Nat) : Bool :=
  allN (d+1) fun a =>
  allN (d-a+1) fun b =>
  allN (d-a-b+1) fun c =>
    let e := d-a-b-c
    (isum (dim d) (fun h => slope d h * six d a b c e h) == 0) &&
    (d%2 == 0 || six d a b c e 0 == 0)

set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

theorem sym_small : allN 13 onImage = true := by decide +kernel
theorem sym_large : allN 5 (fun j => onImage (13+j)) = true := by decide +kernel

end FCI.EvenCert
