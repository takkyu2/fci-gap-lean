module

/-!
# Integer contact coefficients

The coefficients are unnormalised as in (20). A label contains p and a
signed numerator. The spectator index is j = t+i-p. Zero labels are omitted.
-/

@[expose] public section
namespace FCI.Cert

structure Block where
  i : Nat
  entries : List (Nat × Int)

structure Row where
  t : Nat
  ell : Int
  blocks : List Block

def den : Nat := 10^10

def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fact n

def binom (n k : Nat) : Nat :=
  if k ≤ n then fact n / (fact k * fact (n-k)) else 0

def isum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n+1, f => isum n f + f n

def total {α : Type} (f : α → Int) : List α → Int
  | [] => 0
  | x :: l => f x + total f l

/-- Coefficient of X^p in (X-2)^z (X+1)^(T-z). -/
def I₃ (z T p : Nat) : Int :=
  isum (min p z + 1) fun k =>
    (-2:Int)^(z-k) * binom z k * binom (T-z) (p-k)

/-- Coefficient of X^p in (X-1)^a (X+1)^b. -/
def diff (a b p : Nat) : Int :=
  isum (min p a + 1) fun k =>
    (if (a-k)%2 = 0 then (1:Int) else -1) * binom a k * binom b (p-k)

/-- Balanced base-2^32 coefficient extraction. Agreement with diff on
the finite range is checked separately. -/
def fastDiff (a b p : Nat) : Int :=
  let B : Nat := 2^32
  let bias := (B^27-1)/(B-1)*(B/2)
  let digits := (B-1)^a * (B+1)^b + bias
  ((digits / B^p % B : Nat) : Int) - (B/2 : Nat)

def K₄ (d T r p j : Nat) : Int :=
  if p+r ≤ T then fastDiff (d-r) (T-d) p * fastDiff r (T-r-p) j else 0

/-- The leading pair carries the discrete derivative, including its sign. -/
def pair (p a : Nat) : Int :=
  (if a = 0 then 0 else (binom p (a-1) : Int)) - binom p a

def legal (rows : List Row) : Bool :=
  rows.length == 18 && rows.all (fun r => r.t ≤ 8 &&
    decide ((r.blocks.map (·.i)).Pairwise (· < ·)) &&
    r.blocks.all (fun b => b.i ≤ 9 && 2 ≤ r.t + b.i &&
      decide ((b.entries.map Prod.fst).Pairwise (· < ·)) &&
      b.entries.all (fun x => x.1 ≤ 8 && x.1 ≤ r.t + b.i && r.t + b.i - x.1 ≤ 9)))

def etaNum (rows : List Row) : Int := total (fun r : Row => r.ell*r.ell) rows

def contractionDen : Nat := den^2 * 2^8 * fact 8 * fact 9 * fact 9

def contractionNum (rows : List Row) : Int :=
  total (fun r : Row =>
    let len := total (fun b : Block => b.entries.length) r.blocks
    len * total (fun b : Block =>
      total (fun a : Nat × Int =>
        let weight := 2^(8+r.t-a.1) * fact r.t * (fact 8 / fact a.1) *
          (fact 9 / fact (r.t+b.i-a.1)) * (fact 9 / fact b.i)
        a.2 * a.2 * weight) b.entries) r.blocks) rows

def threeDen : Nat := den^2 * 2^17 * fact 9 * fact 17 * 3^17

/-- Signed exchange price minus the three-body contribution in (20),
cleared by the positive common denominator threeDen. -/
def margin (rows : List Row) (z : Nat) : Int :=
  let target := (if z%2 = 0 then (3:Int) else -3) * (3*z-1 : Nat) *
    (threeDen / 2^(z+1))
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

end FCI.Cert
