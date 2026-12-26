module

public import FCI.Cert.Input

/-!
# Integer form on four-body contact amplitudes

h and g stand for the odd relative modes r = 2h+1 and s = 2g+1.
The common positive scale of the integer matrix is
`4^26 · 26! · P^2 · (d!)^2`. The crossed creation labels are i and k.
The negative CAR term is **subtracted** in the matrix to be certified.
-/

@[expose] public section
namespace FCI.Cert

abbrev Table := Nat → Nat → Int

def dim (d : Nat) := (d+1) / 2

def vector (d T h t : Nat) (b : Block) : Int :=
  total (fun a : Nat × Int => a.2 * K₄ d T (2*h+1) a.1 (t+b.i-a.1)) b.entries

def scaledTerm (d h g t : Nat) (u v : Block) : Int :=
  let T := t + u.i + v.i
  if d ≤ T then
    let weight := 2^(1+t+2*(26-T)) * fact t * (fact 26 / fact (T-d))
    vector d T h t u * vector d T g t v * weight
  else 0

/-- Filter the label pairs once, independently of the two tested columns. -/
def pairs (w : List Row) (d : Nat) : List (Nat × Block × Block) :=
  w.flatMap fun r => r.blocks.flatMap fun u =>
    r.blocks.filterMap (fun v =>
      if d ≤ r.t+u.i+v.i then some (r.t, u, v) else none)

def scaledC (w : List Row) (d h g : Nat) : Int :=
  total (fun p : Nat × Block × Block =>
    scaledTerm d h g p.1 p.2.1 p.2.2) (pairs w d)

def cDen : Nat := 4^26 * fact 26 * den^2

def scaledU (d h : Nat) : Nat := 2^(2*h+1) * binom d (2*h+1)

def four (w : List Row) (d : Nat) : Table := fun h g =>
  let a := scaledU d h
  let b := scaledU d g
  let diag : Nat := if h = g then
     (if h = 0 then 198001 else 1) * (cDen / 100000) * fact d * a
    else 0
  scaledC w d h g * a * b + diag

def wedgeTerm (d h a b j : Nat) : Int :=
  pair (a+b-1) a * K₄ d d (2*h+1) (a+b-1) j

/-- Six choices of pair and the Koszul signs of the permutations. -/
def contact (d a b c e h : Nat) : Int :=
  wedgeTerm d h a b c - wedgeTerm d h a c b + wedgeTerm d h a e b +
  wedgeTerm d h b c a - wedgeTerm d h b e a + wedgeTerm d h c e a

def allN : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n+1, p => allN n p && p n

def entry (a : List Int) (i : Nat) := a.getD i 0

def asTable (a : List (List Int)) : Table := fun i j => entry (a.getD i []) j

structure Witness where
  mult : Nat
  nulls : List (List Int)
  gram : List (List Int)

/-- Positive penalty on directions proved to vanish on the image. -/
def gram (a : List (List Int)) : Table := fun h g =>
  total (fun v => entry v h * entry v g) a

def rest (M : Table) (w : Witness) : Table := fun h g =>
  M h g + (w.mult:Int) * gram w.nulls h g - gram w.gram h g

def diagCheck (n : Nat) (R : Table) : Bool :=
  allN n fun h =>
    allN n (fun g => R h g == R g h) &&
    decide (isum n (fun g => if h = g then 0 else ((R h g).natAbs:Int)) < R h h)

def orthCheck (d : Nat) (v : List Int) : Bool :=
  allN (d/4+1) fun a =>
  allN (d/3+1) fun b =>
  allN (d/2+1) fun c =>
    let e := d+1-a-b-c
    if a < b ∧ b < c ∧ c < e then
      isum (dim d) (fun h => contact d a b c e h * entry v h) == 0
    else true

def checked (d : Nat) (w : Witness) : Bool :=
  w.nulls.all (orthCheck d) && diagCheck (dim d) (rest (four rows d) w)

end FCI.Cert
